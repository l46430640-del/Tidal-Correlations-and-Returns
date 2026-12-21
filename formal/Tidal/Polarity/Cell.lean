import Tidal.Polarity.Base

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Polarity
noncomputable section
open scoped NNReal

open BianchiIX Entropy Real
open scoped ENNReal Classical
variable {x y : ℝ} {b c : Bool} {E F : Set (Bool × ℝ)} {n i j k : ℕ}

/-- The kth observation counted back from the next era entrance. -/
def cell (c : Bool) (k : ℕ) (t : ℝ) := {p : Bool × ℝ |
  p.2 ∈ Ranks.tails k t ∧ side (step p).1 k = c}

theorem mcell (c : Bool) (k : ℕ) (t : ℝ) : MeasurableSet (cell c k t) :=
  (measurable_snd (Ranks.mtails ..)).inter
    (measurableSet_eq_fun ((measurable_of_countable fun b => side b k).comp meas.fst) measurable_const)

theorem unique (c : Bool) (k : ℕ) (t : ℝ) :
    sheet (cell c k t) false ∪ sheet (cell c k t) true = Ranks.tails k t ∧
    sheet (cell c k t) false ∩ sheet (cell c k t) true = ∅ := by
  constructor <;> ext x <;> simp only [sheet,cell,step,mem_preimage,mem_inter_iff,mem_union,
    mem_ofPred_eq,mem_empty_iff_false,side] <;> cases c <;> split_ifs <;> simp

theorem mass (c : Bool) (k : ℕ) (t : ℝ) :
    law.real (cell c k t) = gaussMeasure.real (Ranks.tails k t)/2 := by
  have hm := mcell c k t
  rw [measureReal_def,value hm,← measure_union_add_inter _ (msheet hm true),
    (unique ..).1,(unique ..).2,measure_empty,add_zero,ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_ofNat,measureReal_def]
  ring

def test (c : Bool) (k : ℕ) (t : ℝ) := (cell c k t).indicator (fun _ => (1:ℝ))

theorem regular (c : Bool) (k : ℕ) (t : ℝ) : Regular (test c k t) := by
  intro b
  filter_upwards [Ranks.point_gauss,
    measurePreserving_gaussMap.quasiMeasurePreserving.ae (Deviation.off t)] with x hx ht
  apply (show ContinuousAt (fun _ : ℝ => test c k t (b,x)) x from continuousAt_const).congr
  have he : ∀ᶠ y in 𝓝 x, gaussMap y < t ↔ gaussMap x < t := by
    rcases ht.lt_or_gt with h|h
    · exact ((map_cont hx).eventually (eventually_lt_nhds h)).mono fun _ hy => iff_of_true hy h
    exact ((map_cont hx).eventually (eventually_gt_nhds h)).mono fun _ hy =>
      iff_of_false hy.not_gt h.not_gt
  filter_upwards [he,fixed hx] with y hy hd
  simp only [test,indicator,cell,step,Ranks.tails,mem_ofPred_eq,hy,hd]
  congr 1

theorem frequency (h : Typical x) (b c : Bool) (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun n => avg step (test c k t) n (b,x)) atTop
      (𝓝 ((log (k+t)-log k)/(2*log 2))) := by
  have hm : Measurable (test c k t) := measurable_const.indicator (mcell ..)
  have hf (p) : |test c k t p| ≤ 1 := by
    unfold test indicator
    split <;> simp
  have he := h.transfer hm hf (regular c k t) b
  have hv : expectation (test c k t) = law.real (cell c k t) :=
    integral_indicator_one (mcell ..)
  rw [hv,mass,Ranks.tails_law hk ht] at he
  rw [show (log (k+t)-log k)/(2*log 2) = (log (k+t)-log k)/log 2/2 by ring]
  exact he

end
end Tidal.Polarity
