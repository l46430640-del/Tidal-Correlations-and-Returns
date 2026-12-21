import Tidal.Polarity.Clock

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Polarity
noncomputable section
open scoped NNReal

open BianchiIX Entropy Real
open scoped ENNReal Classical
variable {x y : ℝ} {b c : Bool} {E F : Set (Bool × ℝ)} {n i j k : ℕ}
open Shadow Timing
variable {a : Train} {J : ℕ → ℕ} {C t u v : ℝ} {m : ℕ}

/-- Restriction of the alternating train to any predicate on its indices. -/
def events (b c : Bool) (P : ℕ → Prop) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, if side b i = c ∧ P i then 1 else 0

theorem positive_events (b c : Bool) (P : ℕ → Prop) (n : ℕ) : 0 ≤ events b c P n :=
  Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem events_lt (b c : Bool) (r : ℕ → ℝ) (u : ℝ) :
    events b c (fun i => r i < u) = count b c r u := by
  ext n
  unfold events count mark
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl

theorem eventually_subset (b c : Bool) {P Q : ℕ → Prop}
    (hp : ∀ᶠ i in atTop, P i → Q i) :
    ∃ K : ℝ, ∀ n, events b c P n ≤ events b c Q n + K := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp hp
  refine ⟨k,fun n => ?_⟩
  let d := fun i : ℕ => if i < k then (1:ℝ) else 0
  have hd : ∑ i ∈ Finset.range n, d i ≤ (k:ℝ) := by
    calc
      _ ≤ ∑ i ∈ Finset.range (max n k), d i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left ..))
          fun i _ _ => by unfold d; split <;> norm_num
      _ = _ := by
        have he : (Finset.range (max n k)).filter (· < k) = Finset.range k := by
          ext i
          simp only [Finset.mem_filter,Finset.mem_range]
          exact and_iff_right_of_imp fun hi => lt_of_lt_of_le hi (le_max_right ..)
        unfold d
        rw [← Finset.sum_filter,he]
        simp
  apply le_trans _ (add_le_add le_rfl hd)
  unfold events
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold d
  have := show k ≤ i → P i → Q i from hk i
  split_ifs <;> norm_num1
  all_goals (simp_all only [not_lt]; tauto)

theorem subtract_events (b c : Bool) {P Q : ℕ → Prop}
    (hp : ∀ i, Q i → P i) (n : ℕ) :
    events b c (fun i => P i ∧ ¬Q i) n = events b c P n - events b c Q n := by
  unfold events
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hp i
  by_cases hc : side b i = c <;> by_cases hq : Q i <;> simp_all

/-- Bracketing by two exact level tests leaves all choices at the
boundary free. In particular it applies to slightly displaced readings. -/
structure Below (a : Train) (P : ℕ → Prop) (u : ℝ) : Prop where
  lower : ∀ v, 1 ≤ v → v < u → ∀ᶠ i in atTop, q a.r i < v → P i
  upper : ∀ v, u < v → ∀ᶠ i in atTop, P i → q a.r i < v

def Faithful (a : Train) (r : ℕ → ℝ) :=
  ∀ u v : ℝ, 1 ≤ u → u < v → ∀ᶠ i in atTop,
    (q a.r i < u → r i < v) ∧ (r i ≤ u → q a.r i < v)

theorem Faithful.strict {r : ℕ → ℝ} (h : Faithful a r) (hu : 1 ≤ u) :
    Below a (fun i => r i < u) u :=
  ⟨fun v hv h' => (h v u hv h').mono fun _ hi => hi.1,
    fun v h' => (h u v hu h').mono fun _ hi hl => hi.2 hl.le⟩

theorem Faithful.weak {r : ℕ → ℝ} (h : Faithful a r) (hu : 1 ≤ u) :
    Below a (fun i => r i ≤ u) u :=
  ⟨fun v hv h' => (h v u hv h').mono fun _ hi hl => (hi.1 hl).le,
    fun v h' => (h u v hu h').mono fun _ hi => hi.2⟩

theorem faithful {r : ℕ → ℝ} (h : Tendsto (fun i => r i - q a.r i) atTop (𝓝 0)) :
    Faithful a r := by
  intro u v _ huv
  filter_upwards [h.eventually (Ioo_mem_nhds (sub_neg.mpr huv) (sub_pos.mpr huv))]
    with i hi
  constructor <;> intro hh <;> linarith [hi.1,hi.2]

end
end Tidal.Polarity
