import Tidal.Assembly.Ambiguity
import Tidal.Scale.Lag

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Crossover

variable {δ d C σ ε : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ} {l : S}

/-- Both positions are attained, not just defined by an infimum.
No smallness condition on an admissible change is necessary. -/
theorem Aligned.every_split (h : N.Aligned w) (hc : N.Precision) (he : ε ∈ N.changes l) :
    N.Splits l ε := by
  let x := Selection.record u l
  let y := Selection.record u (N.rate l ε)
  have hxy : l.val ≠ (N.rate l ε).val := by
    rw [N.rate_mem he]
    exact (lt_add_of_pos_right l.val ((h.full l).2.1 he)).ne
  apply h.splits he _ (hc.chart.separation l.2 (N.rate l ε).2 hxy).near.spec.2
  have hm : Tendsto (fraction x y) atTop (𝓝 (1/2)) :=
    ((N.model 0 l).selection.law.perturbed ε he).joint.half
  obtain ⟨n,hn⟩ := (hm.eventually_const_lt (by norm_num : (0:ℝ) < 1/2)).exists
  have hg : {i | differs x y i}.Nonempty := by
    by_contra hh
    have ha : Bits x y n := fun i _ => not_not.mp fun hd => hh ⟨i,hd⟩
    rw [fraction,count_zero ha le_rfl,zero_div] at hn
    exact hn.false
  exact ⟨Nat.sInf_mem hg,fun i hi hd => hi.not_ge (Nat.sInf_le
    (show i ∈ {j | differs x y j} from hd))⟩

def Lag (N : Assembly δ d C σ u S) :=
  ∀ l, (∀ ε ∈ N.changes l, N.Splits l ε) ∧ ∀ r > 0, ∀ k : ℕ,
    volume (Ioo 0 r ∩ {ε | ε ∈ N.changes l ∧
      (N.positions l ε).2+3+k ≤ (N.positions l ε).1}) ≤
      ENNReal.ofReal (19*(13/20:ℝ)^k*r)

theorem Aligned.lag (h : N.Aligned w) (hc : N.Precision) (hm : MeasurableSet S) :
    N.Lag := by
  intro l
  refine ⟨fun _ he => h.every_split hc he,fun r hr k => ?_⟩
  refine (measure_mono ?_).trans
    (hc.chart.late_bits hc.small hm (Selection.measurable_record u) l.2 hr k)
  rintro ε ⟨hr,he,hg⟩
  refine ⟨hr,?_,?_⟩
  · rw [← N.rate_mem he]
    exact (N.rate l ε).2
  rw [← N.rate_mem he]
  intro i hi
  by_contra hd
  exact (hi.trans_le hg).not_ge (Nat.sInf_le (show i ∈ {j |
    differs (Selection.record u l) (Selection.record u (N.rate l ε)) j} from hd))

end
end Tidal.Letter.Assembly
