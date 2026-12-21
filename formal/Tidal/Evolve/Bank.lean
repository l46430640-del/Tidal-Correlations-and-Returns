import Tidal.Evolve.Plane

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Evolve
noncomputable section
open scoped NNReal

open Weighted Real AreaWave Weaver Amplify
open scoped ContDiff ENat
variable {f g : Scalar} {u v : Sheet} {ρ : ℝ → ℝ}
  {P w s x t C U Z J K κ E : ℝ} {k j m : ℕ} {o : Turn.Orbit}

abbrev Index (k : ℕ) := Fin (k+1) × Fin 6
def bank (u v : Sheet) (w : ℝ) (k : ℕ) (p : Point) (a : Index k) :=
  jet w a.1.val (cut (error u v a.2) p.1) p.2

theorem collect (hd : Delta w k x E (row u s) (row v s)) :
    ‖bank u v w k (s,x)‖ ≤ E := by
  exact (pi_norm_le_iff_of_nonneg (hd 0).nonneg).mpr fun i =>
    (hd i.2).bounds i.1.val (Nat.le_of_lt_succ i.1.isLt)

namespace Driven
variable (hu : Driven u ρ P) (hv : Driven v ρ P)
include hu hv

theorem continuous (w : ℝ) (k : ℕ) : Continuous (bank u v w k) := by
  apply continuous_pi
  intro a
  exact continuous_const.mul (part_smooth (hu.err hv a.2) a.1.val).continuous

theorem periodic (w : ℝ) (k : ℕ) (s : ℝ) :
    Function.Periodic (fun y => bank u v w k (s,y)) P := by
  intro x; funext i
  have he : Function.Periodic (cut (error u v i.2) s) P := by
    intro y
    exact congrArg₂ (·-·) (congrFun (hu.period s y) _) (congrFun (hv.period s y) _)
  have hh := iteratedDeriv_comp_add_const i.1.val (cut (error u v i.2) s) P
  rw [show (fun x => cut (error u v i.2) s (x+P)) = _ from funext he] at hh
  exact congrArg ((w^i.1.val)*·) (congrFun hh.symm x)

theorem delta (w : ℝ) (k : ℕ) (s x : ℝ) :
    Delta w k x ‖bank u v w k (s,x)‖ (row u s) (row v s) := by
  intro i
  exact ⟨(cut_smooth (hu.err hv i) s).contDiffAt,fun j hj =>
    norm_le_pi_norm (bank u v w k (s,x)) (⟨j,Nat.lt_succ_of_le hj⟩,i)⟩

theorem bound (hw : 0 < w) (he : ‖bank u v w k (s,x)‖ ≤ w)
    (hi : Input C U Z J ‖bank u v w k (s,x)‖)
    (h : Background w k x C U Z J (row v s)) :
    Stability.Bound (bank u v w k) (|ρ s| *(total k C*Exposure.coeff U Z J)) s x := by
  rintro ⟨j,i⟩
  have hm := h.estimate hi (hu.delta hv w k s x) hw he
    (fun i => (hu.spatial s i).differentiable (by simp))
    (fun i => (hv.spatial s i).differentiable (by simp)) i
  obtain ⟨c,hc,hd⟩ := hu.jet_curve hv s x w i j.val
  refine ⟨c,_,hc,hd,?_⟩
  rw [abs_mul,mul_assoc |ρ s|]
  exact mul_le_mul_of_nonneg_left (hm.bounds j.val (Nat.le_of_lt_succ j.isLt)) (abs_nonneg _)

end Driven

end
end Tidal.Evolve
