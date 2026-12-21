import Tidal.MotionPeak.Budget

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

variable {o : Orbit} {γ : ℝ → ℝ} {u : ℝ → Velocity} {a : Train} {i : ℕ}
    {t v d C δ θ : ℝ}

open Axis

/-- The acceleration magnitude of the area normal, multiplied by the
proper time per unit radial parameter. -/
def force (o : Orbit) (θ t : ℝ) := |(pose o t θ).rates.a|

theorem proper_force (o : Orbit) (t θ : ℝ) :
    let k := gamma (pose o t θ).rates O O
    Frame.inner k k = force o θ t^2 := by
  simp [Frame.inner,gamma,force,pow_two]

theorem gradient (o : Orbit) (t θ : ℝ) :
    2*(pose o t θ).rates.a*sin θ = o.R t*(tilt (o.s t) θ+cos θ) := by
  simp only [Polar.rates,pose,Orbit.j,tilt,spin]
  have hp := cone_pos (o.s t) θ
  field_simp
  unfold cone
  linear_combination o.R t*sinh (o.s t)*sin_sq_add_cos_sq θ

theorem force_le (ht : o.a ≤ t) (hs : δ ≤ |sin θ|) :
    force o θ t*δ ≤ o.R t := by
  have he := congrArg abs (gradient o t θ)
  rw [abs_mul,abs_mul,abs_of_pos (two_pos : (0:ℝ)<2),abs_mul,abs_of_pos (o.rpos ht)] at he
  have hr := ((abs_add_le ..).trans (add_le_add (tilt_le (o.s t) θ) (abs_cos_le_one θ)))
  apply (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans
  linarith only [he,mul_le_mul_of_nonneg_left hr (o.rpos ht).le]

theorem cont (o : Orbit) (θ : ℝ) : ContinuousOn (force o θ) (Ici o.a) := by
  intro t ht
  have he := temporal (o := o) ht θ
  exact ((he.J.continuousAt.mul he.ζ.continuousAt).div_const 2).abs.continuousWithinAt

theorem impulse (h : Tail o C) (ht : o.a ≤ t) (hd : 0 < δ) (hs : δ ≤ |sin θ|) :
    ∃ l, Tendsto (primitive o.a (force o θ)) atTop (𝓝 l) ∧
      |l-primitive o.a (force o θ) t| ≤ allowance C (o.T t)/δ := by
  have hp := ((small C).comp o.T_atTop).div_const δ
  rw [zero_div] at hp
  obtain ⟨l,hl,hh⟩ := Horizon.convergence (A := o.a) (f := primitive o.a (force o θ)) hp (by
    intro s hs' u hu
    rw [abs_sub_comm]
    apply Liouville.variation (g := fun w => allowance C (o.T w)/δ) hu
    intro v hv
    have he := hs'.trans hv.1
    obtain ⟨d,hv',hh⟩ := charge h he
    refine ⟨_,_,primitive_deriv (cont _ _) he,hv'.div_const δ,?_⟩
    rw [show |force o θ v| = force o θ v from abs_abs _,← neg_div,le_div_iff₀ hd]
    exact (force_le he hs).trans hh)
  exact ⟨l,hl,(abs_sub_comm ..).le.trans (hh _ ht)⟩

end
end Tidal.MotionPeak
