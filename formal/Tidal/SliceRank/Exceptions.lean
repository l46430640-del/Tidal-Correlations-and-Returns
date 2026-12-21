import Tidal.SliceRank.Jacobian
import Tidal.SliceRank.Pole
import Tidal.SliceRank.Polynomial

open Set Filter Topology Metric MeasureTheory
namespace Tidal.SliceRank
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped Classical ComplexConjugate
variable {H n p W J E t θ s x y : ℝ} {z : ℂ} {o : Orbit}

open Circuit (wave)

theorem at_pole (ht : o.a ≤ t) : ((z = -1 ∧ 0 ≤ o.p t) ∨ (z = 1 ∧ o.p t ≤ 0)) →
    0 < ((first o t).eval z * conj ((second o t).eval z)).re := by
  have hw : |o.j t| < wall o t := by
    rw [Orbit.j,abs_mul,abs_of_pos (o.rpos ht),wall]
    apply mul_lt_mul_of_pos_left _ (o.rpos ht)
    rw [abs_lt]
    constructor <;> linarith only [cosh_sub_sinh (o.s t),cosh_add_sinh (o.s t),
      exp_pos (o.s t), exp_pos (-o.s t)]
  exact witness (o.npos ht) rfl (Surge.positive ht)
    ((o.constraint ht).symm ▸ lt_add_of_pos_right (o.e t) (o.φpos ht)) hw

theorem regular (ht : o.a < t)
    (hv' : ((first o t).eval (wave o t θ)*conj ((second o t).eval (wave o t θ))).re ≠ 0) :
    LinearIndependent ℝ ![fderiv ℝ (fun q => (scalar o q).re) (t,θ),
        fderiv ℝ (fun q => (scalar o q).im) (t,θ)] := by
  have ha : ‖wave o t θ‖ = 1 := Tides.phase_norm (pose_valid ht.le θ)
  have hv : factor o t θ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (coeff_pos (x := (t,θ)) ht.le).ne')
      (pow_ne_zero _ (norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)))
  have hw : wedge (even o) (odd o) (t,θ) ≠ 0 := by
    rw [jacobian ht]
    exact neg_ne_zero.mpr (mul_ne_zero
      (div_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hv)) (o.rpos ht.le).ne')
      hv')
  have he : ∀ᶠ x : Base in 𝓝 (t,θ), scalar o x = ⟨even o x,odd o x⟩ :=
    (continuous_fst.continuousAt.eventually (lt_mem_nhds ht)).mono fun _ hx => scalar_eq hx.le
  have h₁ : (fun q => (scalar o q).re) =ᶠ[𝓝 (t,θ)] even o := he.mono fun _ h => congrArg Complex.re h
  have h₂ : (fun q => (scalar o q).im) =ᶠ[𝓝 (t,θ)] odd o := he.mono fun _ h => congrArg Complex.im h
  rw [h₁.fderiv_eq,h₂.fderiv_eq]
  exact independent hw

theorem selected (ht : o.a < t) (h : (θ = 0 ∧ 0 ≤ o.p t) ∨ (θ = π ∧ o.p t ≤ 0)) :
    LinearIndependent ℝ ![fderiv ℝ (fun q => (scalar o q).re) (t,θ),
        fderiv ℝ (fun q => (scalar o q).im) (t,θ)] := by
  apply regular ht
  apply ne_of_gt
  apply at_pole ht.le
  rcases h with ⟨rfl,hp⟩|⟨rfl,hp⟩
  · obtain ⟨h₁,h₂⟩ := Rigidity.north (o.s t)
    exact .inl ⟨Complex.ext (by simp [wave,pose,Tides.phase,h₁]) (by simp [wave,pose,Tides.phase,h₂]),hp⟩
  refine .inr ⟨?_,hp⟩
  have hh : tilt (o.s t) π = 1 := by
    rw [tilt,div_eq_iff (cone_pos ..).ne']
    simp [cone,add_comm]
  apply Complex.ext <;> simp [wave,pose,Tides.phase,hh,spin]

theorem exceptions (ht : o.a < t) :
    ∃ B : Finset ℂ, B.card ≤ 6 ∧ ∀ θ, wave o t θ ∉ B →
      LinearIndependent ℝ ![fderiv ℝ (fun q => (scalar o q).re) (t,θ),
        fderiv ℝ (fun q => (scalar o q).im) (t,θ)] := by
  have hw : ∃ z : ℂ, ‖z‖ = 1 ∧ ((z = -1 ∧ 0 ≤ o.p t) ∨ (z = 1 ∧ o.p t ≤ 0)) := by
    rcases le_total 0 (o.p t) with hp|hp
    · exact ⟨-1,by simp,.inl ⟨rfl,hp⟩⟩
    exact ⟨1,by simp,.inr ⟨rfl,hp⟩⟩
  obtain ⟨z,hz,hd⟩ := hw
  obtain ⟨B,hB,hb⟩ := Cubic.bound _ _ hz (at_pole ht.le hd)
  refine ⟨B,hB,fun θ hθ => regular ht (fun he => hθ (hb _ ?_ he))⟩
  exact Tides.phase_norm (pose_valid ht.le θ)

end
end Tidal.SliceRank
