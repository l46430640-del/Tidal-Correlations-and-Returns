import Tidal.BandFlux.Cut

open Set Filter Topology Metric MeasureTheory
namespace Tidal.BandFlux
noncomputable section
open scoped NNReal

open Real Flux Areal
open Turn (State)
open scoped ENNReal Classical
variable {A N H L C T : ℝ} {B : Set ℝ} {S : Set Screen} {u v : Screen} {x : State}


def allowed (C : ℝ) (x : State) :=
  ∀ t ≥ 0, C < flow t x 0 → Bounded C (flow t x)

def layer (A C : ℝ) := {v : Screen |
  0 < v 2 ∧ (∀ i, |v i| ≤ C) ∧ Active (Generic.initial A v) ∧ allowed C (Generic.initial A v)}

theorem measurable_layer (A : ℝ) (hc : 1 ≤ C) : MeasurableSet (layer A C) := by
  let g := fun x : State => log (max 1 (x 0))
  have hg : Continuous g := (continuous_const.max (continuous_apply _)).log
    (fun x => (zero_lt_one.trans_le (le_max_left ..)).ne')
  let F := {x : State | Turn.State.h x*x 0 ≤ C ∧ |x 4| ≤ C*x 0*g x^3}
  have hf : IsClosed F :=
    (isClosed_le (Selection.cont_h.mul (continuous_apply _)) continuous_const).inter
      (isClosed_le (continuous_apply 4).abs
        ((continuous_const.mul (continuous_apply _)).mul (hg.pow 3)))
  have ha : MeasurableSet {x | allowed C x} := by
    have he := Selection.always ((isOpen_lt (continuous_const (y := C)) (continuous_apply 0)).inter
      hf.isOpen_compl) (isClosed_univ (X := State))
    convert he using 1
    ext x
    simp only [allowed,mem_ofPred_eq,mem_univ,true_implies,mem_inter_iff,mem_compl_iff,
      not_and,not_not]
    apply forall_congr' fun t => forall_congr' fun _ => forall_congr' fun ht => ?_
    simp only [F,mem_ofPred_eq,g,max_eq_right (hc.trans ht.le),Bounded,
      le_div_iff₀ (one_pos.trans (hc.trans_lt ht))]
  have hi : Measurable (Generic.initial A) := by
    apply measurable_pi_lambda
    intro i
    fin_cases i <;> simp [Generic.initial] <;> fun_prop
  have hv : MeasurableSet {x : State | Active x} := by
    unfold Active Turn.State.j Turn.State.R
    exact measurableSet_lt (by fun_prop) (by fun_prop)
  have hb : MeasurableSet {v : Screen | ∀ i, |v i| ≤ C} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (isClosed_le (continuous_apply i).abs continuous_const).measurableSet
  exact (measurableSet_lt measurable_const (measurable_pi_apply _)).inter
    (hb.inter ((hi hv).inter (hi ha)))

theorem finite (A C : ℝ) : Bornology.IsBounded (layer A C) := by
  apply (isBounded_closedBall : Bornology.IsBounded (closedBall (0:Screen) C)).subset
  intro v hv
  rw [mem_closedBall,dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (hv.2.1 0))).mpr
    fun i => (Real.norm_eq_abs _).le.trans (hv.2.1 i)

end
end Tidal.BandFlux
