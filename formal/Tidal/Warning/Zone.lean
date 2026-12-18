import Tidal.Cluster.Two
import Tidal.Spelling.Metric

open Set Filter Topology Real MeasureTheory
namespace Tidal.Warning
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Subsequence (letter)
open Spelling (alternating)
open Fresh (spell)

/-- At a long split digit the opposite phase can fill the whole
interval below one third. The second test retains a following zero. -/
def zone (v : ℕ → Bool) (s : ℕ) (extra : Bool) :=
  {x ∈ Ioo (0:ℝ) (1/3) | gaussMap x ∈ spell v s ∧
    (extra = true → letter x (s+1) = false)}

def area (v : ℕ → Bool) (s : ℕ) :=
  phase.real (zone v s false) + phase.real (zone v s true)

def error (j : ℕ) := area alternating (2*j-1)

variable {v : ℕ → Bool} {x y d : ℝ} {s n : ℕ} {b : Bool}

theorem zone_meas (v : ℕ → Bool) (s : ℕ) (b : Bool) : MeasurableSet (zone v s b) := by
  refine measurableSet_Ioo.inter ((measurable_gaussMap (Fresh.measurable_spell v s)).inter ?_)
  change MeasurableSet {x | b = true → letter x (s+1) = false}
  cases b
  · simp
  simp only [true_implies]
  exact
    (measurableSet_eq_fun (mbit.comp (measurable_gaussMap.iterate (s+1)))
      (measurable_const (a := false)))

/-- Use one margin for all three trials, retaining both colors past
the matched prefix. -/
def safe (v : ℕ → Bool) (s : ℕ) (b : Bool) (d : ℝ) :=
  {x ∈ zone v s b | 2*65536*d < x ∧
    ∀ y, Point y → |x-y| ≤ 65536*d →
      y ∈ zone v s b ∧ letter y (s+1) = letter x (s+1) ∧
        letter y (s+2) = letter x (s+2)}

theorem safe_mono {e : ℝ} (h : d ≤ e) : safe v s b e ⊆ safe v s b d :=
  fun _ h' => ⟨h'.1,by linarith only [h,h'.2.1],fun _ hy ht =>
    h'.2.2 _ hy (by linarith only [h,ht])⟩

theorem safe_mem (ht : x ∈ zone v s b) (hx : Base x) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), x ∈ safe v s b d := by
  have hp := ht.1.1
  have hq := ht.1.2
  obtain ⟨r,hr,he,hn⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and
    ((hx.prefix 1).and ((depth_top x).eventually (eventually_gt_atTop (s+2))))).exists
  have h : 0 < min (r/65536) (min (x/(2*65536)) ((1/3-x)/65536)) :=
    lt_min (by positivity) (lt_min (by positivity) (by linarith))
  filter_upwards [(eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds] with d hd
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hd
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp h₂
  refine ⟨ht,by linarith,?_⟩
  intro y hy hg
  have ha := (he _ hy (by linarith only [h₁,hg])).2
  have hb : letter y (s+1) = letter x (s+1) := (ha _ (by omega)).symm
  refine ⟨⟨⟨hy.1.1,by linarith only [h₃,(abs_le.mp hg).1]⟩,?_,fun e =>
    hb.trans (ht.2.2 e)⟩,hb,(ha _ (by omega)).symm⟩
  intro i hi
  have hh : letter x (1+i) = letter y (1+i) := ha _ (by omega)
  rw [Subsequence.letter_tail,Subsequence.letter_tail,Function.iterate_one] at hh
  exact hh.symm.trans (ht.2.1 i hi)

theorem safe_size (v : ℕ → Bool) (s : ℕ) (b : Bool) :
    Tendsto (fun d => phase.real (safe v s b d)) (𝓝[>] 0) (𝓝 (phase.real (zone v s b))) := by
  let u (n : ℕ) := 1/(n+1:ℝ)
  let S (n : ℕ) := safe v s b (u n)
  have hm : Monotone S := fun i j hij => safe_mono
    (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have he : phase (zone v s b) = phase (⋃ n, S n) := by
    apply measure_congr
    filter_upwards [base_ae] with x hx
    refine propext ⟨fun h => ?_,fun h => ?_⟩
    · have hu : Tendsto u atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_one_div_add_atTop_nhds_zero_nat,.of_forall (fun i => show 0 < u i by
          unfold u; positivity)⟩
      exact mem_iUnion.mpr (hu.eventually (safe_mem h hx)).exists
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    exact hn.1
  have hlim : Tendsto (fun n => phase.real (S n)) atTop (𝓝 (phase.real (zone v s b))) := by
    rw [measureReal_def,he]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hm)
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨n,hn⟩ := (hlim.eventually (lt_mem_nhds ha)).exists
    have hp : 0 < u n := by unfold u; positivity
    filter_upwards [(eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds] with d hd
    exact lt_of_lt_of_le hn (measureReal_mono (safe_mono hd.le))
  intro a ha
  exact .of_forall fun _ => (measureReal_mono (fun _ h => h.1 :
    safe v s b _ ⊆ zone v s b)).trans_lt ha

theorem zone_digit (ht : gaussMap^[n] x ∈ zone v s b) : 3 ≤ digit x n := by
  refine Nat.le_floor ?_
  rw [Nat.cast_ofNat,le_div_iff₀ ht.1.1]
  linarith only [ht.1.2]

end
end Tidal.Warning
