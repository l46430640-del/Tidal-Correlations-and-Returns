import Tidal.HorizonGap.Light

open Set Filter Topology Metric MeasureTheory
namespace Tidal.HorizonGap
noncomputable section
open scoped NNReal

open Real Turn Homogeneous Quadrature Landing Reduced Horizon LongWave
open scoped ENNReal
variable {o : Orbit} {g G : World} {A B C P L κ c θ F t s u x a b δ α β : ℝ}
  {R V : ℝ → ℝ}

def gain (o : Orbit) (κ b : ℝ) (t : ℝ) :=
  exp (-clock o κ o.a)*exp (-o.T o.a)/b^3*exp (t-clock o κ o.a)

theorem d_gain (o : Orbit) (κ b t : ℝ) : HasDerivAt (gain o κ b) (gain o κ b t) t := by
  apply (((hasDerivAt_id' t).sub_const _).exp.const_mul _).congr_deriv
  simp [gain]

theorem early (h : Twin o κ P g) (e : Entry o a b C) (hw : Radial o κ c θ L G)
    (ht : o.a ≤ t) (hs : t-o.a ≤ delay o C) :
    rays G (clock o κ t)-rays g (clock o κ t) ≤ gain o κ b (clock o κ t) := by
  have hb := e.density
  have hn := o.npos ht
  have hv : 0 < vertical o κ g t := positive ..
  have hj := h.control e ht hs
  rw [error,show -2*elapsed o t = -(2*elapsed o t) by ring,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hj
  rw [base_speed g,rays,hw.light ht]
  change exp _/o.n t - exp _/vertical o κ g t ≤ _
  rw [div_sub_div _ _ hn.ne' hv.ne',mul_comm (o.n t) (exp _),← mul_sub]
  apply le_trans (b := exp (-clock o κ t)*(exp (2*elapsed o t)*(exp (-o.T o.a)/b))/(b*b))
  · have he := e.initial ht hs
    apply div_le_div₀ (by positivity) _ (by positivity) _
    · exact mul_le_mul_of_nonneg_left hj (exp_pos _).le
    exact mul_le_mul he (he.trans (h.ge ht)) hb.le hn.le
  have hh : exp (-clock o κ t)*exp (2*elapsed o t) =
      exp (-clock o κ o.a)*exp (clock o κ t-clock o κ o.a) := by
    rw [← exp_add,← exp_add]
    unfold clock elapsed
    congr 1
    ring
  rw [gain,← mul_assoc,hh]
  exact le_of_eq (by ring)

theorem accumulate (h : Twin o κ P g) (e : Entry o a b C) (hw : Radial o κ c θ L G)
    (hr : Remaining R (rays G)) (hv : Remaining V (rays g))
    (ht : o.a ≤ t) (hs : t-o.a ≤ delay o C) :
    R (clock o κ o.a) - V (clock o κ o.a) ≤
      R (clock o κ t) + gain o κ b (clock o κ t) := by
  have hd := deriv_compare (f := V-R) (g := gain o κ b) (time_mono le_rfl ht κ) (by
    intro u hu
    obtain ⟨s,hh,rfl⟩ := times le_rfl hu ht
    refine ⟨_,_,(hv.deriv _).sub (hr.deriv _),d_gain ..,?_⟩
    linarith only [early h e hw hh.1 (by linarith only [hs,hh.2])])
  have hb := e.density
  have he : 0 ≤ gain o κ b (clock o κ o.a) := by unfold gain; positivity
  simp only [Pi.sub_apply] at hd
  linarith only [hd,he,hv.pos (clock o κ t)]

end
end Tidal.HorizonGap
