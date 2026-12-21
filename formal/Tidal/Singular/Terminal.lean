import Tidal.Singular.Balance
import Tidal.Singular.Polar

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Singular
noncomputable section
open scoped NNReal

open Bounds Strip
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {b : α × ℝ → X → Free} {u v : α × ℝ → X → State}
variable {s : Scale α} {γ : ℝ} {p : EndData α X}

/-- Control in the original physical variables, relative to their terminal
asymptotes. The potential is normalized by its value at infinity. -/
structure Terminal (h : Margins s R p γ) (e : X)
    (y : α × ℝ → X → State) (Q : α × ℝ → X → ℂ) : Prop where
  exact : LocalWave.Exact h.band R e y
  potential : LocalWave.Potential h.band R e y Q
  decay : Fast h.band R Q
  error : ∀ i, Fast h.band R (fun z x => y z x i - reference p e z x i)
  blue : Fast h.band R (fun z x => Complex.exp (y z x .f) * y z x .p)
  inverse : Tame h.band.scale (fun z x => LocalWave.invn (y z x))

theorem Weighted.inverse [FiniteDimensional ℂ X] (q : Weighted s R p e γ u) :
    Tame q.data.band.scale (fun z x => LocalWave.invn (recover p e γ u z x)) := by
  have h := q.prepared.invn q.correction
  have hi := q.data.invn.tame.pull q.data.band.fst
  have hr := (q.prepared.rho.mul (q.correction .l)).neg
  refine ⟨h.1.diff,?_⟩
  have hb : Bounds.Bounded (q.data.band.space X) (fun z =>
      Complex.exp (-((p.free e γ z.1 z.2).ρ * u z.1 z.2 .l))) := by
    apply (Bounds.Bounded.const _ (Complex.exp 1)).mono
    filter_upwards [hr.small zero_lt_one] with z hz
    rw [Complex.norm_exp,Complex.norm_exp,Complex.one_re]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hz)
  apply (hi.size.mul hb).congr
  refine .of_forall fun z => ?_
  dsimp only
  rw [← Complex.exp_add,← neg_add]
  rfl

theorem terminal [FiniteDimensional ℂ X] (h : Margins s R p γ)
    (he : e ∈ R) (hen : ‖e‖ ≤ 1) (hb : Balanced s e p) :
    ∃ y Q, Terminal h e y Q := by
  obtain ⟨u,q⟩ := h.choose he hen
  obtain ⟨Q,hQ,hp⟩ := q.potential hen
  exact ⟨recover p e γ u,Q,q.exact hb,hp,hQ,q.accurate,q.blue,q.inverse⟩

namespace Terminal
variable {h : Margins s R p γ} {Q : α × ℝ → X → ℂ}
  (q : Terminal h e u Q)
include q

theorem initial (i : Slot) :
    Rapid s p.start (fun j x => u (j,p.start j) x i - reference p e (j,p.start j) x i) :=
  ((q.error i).at_time (a := p.start) (.of_forall fun i => le_refl (p.start i))).2

theorem derivatives [FiniteDimensional ℂ X] (he : e ∈ R) (i : Slot) (k : ℕ) :
    Fast h.band R (fun z => (Jets.D e)^[k] (fun x => u z x i - reference p e z x i)) :=
  (q.error i).iterate he k

end Terminal

end
end Tidal.Singular
