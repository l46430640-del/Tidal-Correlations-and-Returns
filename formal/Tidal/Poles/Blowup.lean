import Tidal.Poles.Changing
import Tidal.Optics.Weights
import Tidal.Liouville.Tail

open Set Filter Topology Real
namespace Tidal.Poles
noncomputable section
open Turn Tidal.Frame Tides Particle
open scoped Classical Matrix

open Optics

/-! The off-block entries of the pencil alone force uniform
divergence of the electric plus magnetic power of the normals. -/

variable {o : Orbit} {t θ : ℝ}

theorem power_lower (r : Polar) :
    2*r.D^2*(r.P^2+r.J^2) ≤ power (A r) := by
  have hx : Complex.normSq (A r 0 2) = r.D^2*r.J^2 := by
    simp [A,pencil,data,Sym.entry,Complex.normSq_ofReal,pow_two]
  have hy : Complex.normSq (A r 1 2) = r.D^2*r.P^2 := by
    simp [A,pencil,data,Sym.entry,Complex.normSq_ofReal,pow_two]
  have hx' : A r 2 0 = A r 0 2 := rfl
  have hy' : A r 2 1 = A r 1 2 := rfl
  simp [power,Fin.sum_univ_succ]
  rw [hx',hy',hx,hy]
  linarith only [Complex.normSq_nonneg (A r 0 0),Complex.normSq_nonneg (A r 1 1),
    Complex.normSq_nonneg (A r 2 2),Complex.normSq_nonneg (A r 0 1),
    Complex.normSq_nonneg (A r 1 0)]

theorem scaled {r : Polar} (hr : r.valid) {ℓ : ℝ} (hl : 0 < ℓ) :
    power (A r) = 16*ℓ^4*power (physical r ℓ) := by
  rw [physical_eq hr]
  have h : Complex.normSq (((ℓ:ℂ)^2)⁻¹*(Tides.phase r/4)) = (16*ℓ^4)⁻¹ := by
    rw [Complex.normSq_eq_norm_sq]
    simp [phase_norm hr,abs_of_pos hl]
    field_simp
    ring
  simp only [power,Matrix.smul_apply,smul_eq_mul,map_mul,h,← Finset.mul_sum]
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

theorem polar_trace (ht : o.a ≤ t) (hs : sin θ = 0) :
    Rigidity.scalar o (t,θ) = (power (physical (pose o t θ) (lapse o t θ)):ℂ) := by
  let M := physical (pose o t θ) (lapse o t θ)
  have he : Mᴴ = M := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    apply Complex.ext
    · rw [Complex.star_def,Complex.conj_re]
      simp only [M,physical_eq (pose_valid ht _),A,Matrix.smul_apply,Matrix.of_apply]
      fin_cases i <;> fin_cases j <;> rfl
    simp [M,physical,Weyl,(quiet ht hs).1,sq]
  change Matrix.trace (M^2) = _
  rw [pow_two,← trace_power,he]

theorem cone_bound (ht : o.a ≤ t) (ha : 1 ≤ o.amp t) (θ : ℝ) :
    o.R t^2 * cone (o.s t) θ^2 ≤ 8*o.e t := by
  have he : o.R t^2 ≤ o.e t := (one_le_div (sq_pos_of_pos (o.rpos ht))).mp ha
  have hc := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (cone_pos (o.s t) θ).le (cone_upper _ _) 2) (sq_nonneg (o.R t))
  refine hc.trans ?_
  rw [mul_pow,cosh_sq]
  unfold Orbit.e Orbit.j at he ⊢
  linarith only [he,sq_nonneg (o.p t)]

theorem estimate (ht : o.a ≤ t) (ha : 1 ≤ o.amp t) (θ : ℝ) :
    1/(64*o.R t^6*o.φ t) ≤ power (physical (pose o t θ) (lapse o t θ)) := by
  have hR := o.rpos ht
  have hφ := o.φpos ht
  have hℓ := lapse_pos ht θ
  have he : 0 < o.e t :=
    (div_pos_iff_of_pos_right (sq_pos_of_pos hR)).mp (o.amp_pos ht)
  have hi := power_lower (pose o t θ)
  rw [scaled (pose_valid ht θ) hℓ] at hi
  change 2*√(o.φ t)^2*o.e t ≤ _ at hi
  rw [sq_sqrt hφ.le] at hi
  refine le_trans ?_ ((div_le_iff₀' (by positivity)).mpr hi)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  simp only [lapse,show (4:ℕ) = 2*2 by rfl,pow_mul,mul_pow,sq_sqrt hφ.le,root_sq]
  linarith only [mul_le_mul_of_nonneg_left (cone_bound ht ha θ)
    (show 0 ≤ o.R t^6*o.φ t^2 by positivity)]

theorem uniform (o : Orbit) (K : ℝ) :
    ∀ᶠ t in atTop, ∀ θ : ℝ, K ≤ power (physical (pose o t θ) (lapse o t θ)) := by
  have hφ : Tendsto o.φ atTop (𝓝 0) := by
    have he := o.h_zero.pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      ((eventually_ge_atTop o.a).mono fun t ht => (o.φpos ht).le) ?_
    filter_upwards [eventually_ge_atTop o.a] with t ht
    have h : 0 ≤ o.e t := by unfold Orbit.e; positivity
    linarith only [h,o.constraint ht,sq_nonneg (o.h t-2*o.n t)]
  have hv : Tendsto (fun t => 64*o.R t^6*o.φ t) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (((Liouville.vanishes_R o).pow 6).const_mul 64).mul hφ
    filter_upwards [eventually_ge_atTop o.a] with t ht
    exact mul_pos (by have := o.rpos ht; positivity) (o.φpos ht)
  filter_upwards [eventually_ge_atTop o.a,o.amplitude.eventually (eventually_ge_atTop 1),
    hv.inv_tendsto_nhdsGT_zero.eventually (eventually_ge_atTop K)] with t ht ha hk θ
  refine le_trans ?_ (estimate ht ha θ)
  rw [one_div]
  exact hk

theorem diverges (o : Orbit) (hs : sin θ = 0) :
    Tendsto (fun t => (Rigidity.scalar o (t,θ)).re) atTop atTop := by
  apply tendsto_atTop.2
  intro K
  filter_upwards [eventually_ge_atTop o.a,uniform o K] with t ht hk
  rw [polar_trace ht hs,Complex.ofReal_re]
  exact hk θ

end
end Tidal.Poles
