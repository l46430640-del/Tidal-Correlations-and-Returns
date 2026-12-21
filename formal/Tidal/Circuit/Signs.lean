import Tidal.Circuit.Half

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Circuit
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Tides Rigidity
variable {o : Orbit} {t θ x y c d b : ℝ} {z : ℂ}

theorem traverse (ht : o.a ≤ t) (hx : sin x = 0) :
    ∃ u v w : ℝ, x < u ∧ u < v ∧ v < w ∧ w < x+π ∧
      (scalar o (t,u)).re = 0 ∧ (scalar o (t,u)).im < 0 ∧
      (scalar o (t,v)).re < 0 ∧ (scalar o (t,v)).im = 0 ∧
      (scalar o (t,w)).re = 0 ∧ 0 < (scalar o (t,w)).im := by
  obtain ⟨v,hv,he⟩ := half (x := x) (a := π) ht hx ⟨pi_pos,by linarith only [pi_pos]⟩
  have hl := pole ht hx
  have hr := pole (o := o) (t := t) (θ := x+π) ht (by simp [sin_add,hx])
  have hu : -2*x-π/2 ∈ Ioo (angle o t v) (angle o t x) := by
    rw [he,hl]; constructor <;> linarith only [pi_pos]
  have hw : -2*x-(π+π/2) ∈ Ioo (angle o t (x+π)) (angle o t v) := by
    rw [he,hr]; constructor <;> linarith only [pi_pos]
  obtain ⟨u,hu',hu''⟩ := intermediate_value_Icc' hv.1.le
    (continuous_angle ht).continuousOn (Ioo_subset_Icc_self hu)
  obtain ⟨w,hw',hw''⟩ := intermediate_value_Icc' hv.2.le
    (continuous_angle ht).continuousOn (Ioo_subset_Icc_self hw)
  have hh := twice hx
  obtain ⟨a,ha,huv⟩ := (radial ht).value u
  obtain ⟨b,hb,hvv⟩ := (radial ht).value v
  obtain ⟨c,hc,hwv⟩ := (radial ht).value w
  rw [hu'',sub_eq_add_neg,multiply,hh,one_mul,parts] at huv
  rw [he,sub_eq_add_neg,multiply,hh,one_mul,parts] at hvv
  rw [hw'',sub_eq_add_neg,multiply,hh,one_mul,parts] at hwv
  refine ⟨u,v,w,hu'.1.lt_of_ne ?_,hu'.2.lt_of_ne ?_,hw'.1.lt_of_ne ?_,hw'.2.lt_of_ne ?_,?_⟩
  · rintro rfl; exact hu.2.ne hu''.symm
  · rintro rfl; exact hu.1.ne hu''
  · rintro rfl; exact hw.2.ne hw''.symm
  · rintro rfl; exact hw.1.ne hw''
  simp [huv,hvv,hwv,ha,hb,hc,cos_add,sin_add]

end
end Tidal.Circuit
