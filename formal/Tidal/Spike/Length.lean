import Tidal.Spike.Entrances

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Spike
noncomputable section
open scoped NNReal

open Real Shadow Pulse Polarity Latitude
open scoped Classical
variable {a : Train} {r : ℕ → ℝ} {N : ℝ → ℕ} {C u v d : ℝ}
  {b c : Bool} {n i k : ℕ} {P Q : ℕ → Prop}

/-- Starting with reading i, there are n more readings at this pole
before and including the next end. -/
def remaining (r : ℕ → ℝ) (i : ℕ) (n : ℕ) :=
  endAt r (i+2*n) ∧ ∀ k < n, ¬endAt r (i+2*k)

def length (r : ℕ → ℝ) (n : ℕ) (i : ℕ) :=
  endAt r i ∧ remaining r (i+2) n

theorem succ (r : ℕ → ℝ) (i n : ℕ) :
    remaining r i (n+1) ↔ ¬endAt r i ∧ remaining r (i+2) n := by
  have add (k : ℕ) : i+2*(k+1) = i+2+2*k := by omega
  unfold remaining
  rw [add]
  constructor
  · exact fun ⟨ha,hb⟩ =>
      ⟨by simpa using hb 0 (Nat.succ_pos _),ha,fun k hk => by
        rw [← add]
        exact hb _ (Nat.succ_lt_succ hk)⟩
  rintro ⟨ha,hb,hc⟩
  refine ⟨hb,fun k hk => ?_⟩
  cases k with
  | zero => simpa using ha
  | succ k =>
    rw [add]
    exact hc k (Nat.succ_lt_succ_iff.mp hk)

def edge (n : ℕ) := (2:ℝ)*n+1

theorem edge_next (n : ℕ) : edge (n+1) = edge n+2 := by simp [edge]; ring

theorem edge_low (n : ℕ) : 1 ≤ edge n := le_add_of_nonneg_left (by positivity)

theorem bin (h : Shadow.Regular a.r) (i n : ℕ) :
    remaining (q a.r) i n ↔ q a.r i ∈ Ico (edge n) (edge (n+1)) := by
  induction n generalizing i with
  | zero =>
    have h₁ := q_high h i
    simp [remaining,endAt,edge,h₁.le]
    norm_num
  | succ n ih =>
    rw [succ,ih,mem_Ico,mem_Ico,endAt,not_lt,edge_next (n+1),edge_next n]
    constructor
    · rintro ⟨hg,hh⟩
      rw [next h hg] at hh
      constructor <;> linarith [hh.1,hh.2]
    rintro ⟨hl,hu⟩
    have hh : 3 ≤ q a.r i := by linarith [edge_low n]
    rw [next h hh]
    exact ⟨hh,by linarith,by linarith⟩

theorem transport (h : ∀ᶠ i in atTop, endAt r i ↔ endAt (q a.r) i) :
    ∀ᶠ i in atTop, ∀ n, length r n i ↔ length (q a.r) n i := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop m] with i hi n
  have he (k : ℕ) := hm (i+2+2*k) (by omega)
  simp only [length,remaining,he,hm i hi]

theorem length_bin (h : Shadow.Regular a.r) (n i : ℕ) :
    length (q a.r) n i ↔ begins (q a.r) (edge (n+1)) i ∧ ¬begins (q a.r) (edge n) i := by
  rw [length,bin h,mem_Ico,begins,begins,← not_lt]
  tauto

end
end Tidal.Spike
