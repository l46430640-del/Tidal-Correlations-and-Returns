import Tidal.Singular.Potential

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Singular
noncomputable section
open scoped NNReal

open Bounds Strip
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {b : α × ℝ → X → Free} {u v : α × ℝ → X → State}
variable {s : Scale α} {γ : ℝ} {p : EndData α X}

theorem perturb_exp {f g : α × ℝ → X → ℂ}
    (hf : Fast B R (fun z x => Complex.exp (f z x)))
    (hg : Fast B R (fun z x => g z x - f z x)) :
    Fast B R (fun z x => Complex.exp (g z x)) := by
  simpa only [← Complex.exp_add,add_sub_cancel] using hf.mul hg.exp_mild

theorem Margins.red (h : Margins s R p γ) {f : α × ℝ → X → ℂ}
    (hf : Fast h.band R (fun z x => f z x - p.fLine z x)) :
    Fast h.band R (fun z x => Complex.exp (-((z.2:ℂ)+f z x))) := by
  have hm : Fast h.band R (fun z x => Complex.exp (-((z.2:ℂ)+p.fLine z x))) := by
    apply Fast.exp (Regular.time.add h.fLine.1).neg (mul_pos (by norm_num : (0:ℝ)<2) h.pos)
    filter_upwards [h.clearance] with z hz
    simp
    linarith [hz.2.1]
  apply perturb_exp hm
  simpa only [sub_neg_eq_add,neg_add_cancel_left,neg_sub,neg_add_eq_sub,
    add_sub_add_left_eq_sub] using hf.neg

theorem Margins.twist (h : Margins s R p γ) {f : α × ℝ → X → ℂ}
    (hf : Fast h.band R (fun z x => f z x - p.dLine z x)) :
    Fast h.band R (fun z x => Complex.exp (f z x)) := by
  exact perturb_exp (Fast.exp h.dLine.1 (mul_pos (by norm_num : (0:ℝ)<2) h.pos)
    (h.clearance.mono fun _ hz => hz.2.2)) hf

namespace Weighted
variable [FiniteDimensional ℂ X] (q : Weighted s R p e γ u)
include q

/-- Y F = exp((γ−1)T) Z u_p. Estimating the unweighted error
in F alone would lose the exponentially growing factor Y. -/
theorem blue : Fast q.data.band R (fun z x =>
    Complex.exp (recover p e γ u z x .f) * recover p e γ u z x .p) := by
  have hl : Fast q.data.band R (fun z _ => Complex.exp (((γ:ℂ)-1)*z.2)) := by
    apply Fast.exp (((Regular.real_const γ).sub (.const rfl)).mul .time)
      (sub_pos.mpr (show γ < 1 by linarith [q.data.small]))
    filter_upwards with z
    simp [neg_sub]
  have hz := q.data.red (f := fun z x => recover p e γ u z x .f) (q.accurate .f)
  have he (b : Free) (a : State) : Complex.exp (b.actual a .f) * b.actual a .p =
      Complex.exp ((b.γ-1)*b.T) * Complex.exp (-(b.T+b.actual a .f)) * a .p := by
    simp only [Free.actual,Free.ρ,Free.pol,← mul_assoc,← Complex.exp_add]
    ring_nf
  simp only [recover,he]
  exact (hl.mul hz.mild).mul (q.correction .p)

end Weighted

end
end Tidal.Singular
