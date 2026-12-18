import Tidal.Alert.Records

open Set Filter Topology Real
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy
open Crossover (First)
open Letter Letter.Sensor
open scoped Classical

variable {α γ : Type} {f : Bool × ℕ → α} {k : Bool × ℕ → γ}
  {x y r s M : ℝ} {a i j n g : ℕ}

theorem certain.prefix (h : certain x r j) (hi : i ≤ j) : certain x r i :=
  ⟨h.1,h.2.1,fun _ hu => h.2.2 _ (hu.trans hi)⟩

theorem Input.found (h : Input x y a r s M) (hn : split f x y n) (ha : a ≤ n) :
    Found f r s (exp (-M)) j ↔ certain r (exp (-M)) j ∧ certain s (exp (-M)) j ∧ a+j = n :=
  found_iff hn ha (h.1.trans (half_le_self (exp_pos _).le)) (h.2.trans (half_le_self (exp_pos _).le))

theorem Input.index (h : Input x y a r s M) (hn : split f x y n) (ha : a ≤ n)
    (hf : yes f r s M) : Found f r s (exp (-M)) (n-a) := by
  obtain ⟨j,hj⟩ := hf
  rw [← ((h.found hn ha).mp hj).2.2,Nat.add_sub_cancel_left]
  exact hj

/-- Certifying the later split automatically certifies the earlier one
on those same two readings. This holds even for different observables. -/
theorem Input.earlier (h : Input x y a r s M) (hg : split f x y g) (hn : split k x y n)
    (ha : a ≤ g) (hle : g ≤ n) (hk : yes k r s M) : yes f r s M := by
  obtain ⟨j,hj⟩ := hk
  obtain ⟨hr,hs,hj⟩ := (h.found hn (ha.trans hle)).mp hj
  have hi : g-a ≤ j := by omega
  exact ⟨g-a,(h.found hg ha).mpr ⟨hr.prefix hi,hs.prefix hi,by omega⟩⟩

variable {L d : ℕ} {m b K : ℝ} {p q : ℕ → ℝ}

structure Combined (x m b K : ℝ) (L g n a d : ℕ) (p q : ℕ → ℝ) : Prop where
  bits : Report Prod.fst x m b K L g a p q
  lengths : Report Prod.snd x m b K L n d p q
  by_bit : g ≤ n → a ≤ d
  by_length : n ≤ g → d ≤ a
  stop : IsLeast (successes Prod.fst b L p q ∩ successes Prod.snd b L p q) (max a d)
  ahead : max a d < min g n
  predicted : let i := max a d
    Found Prod.fst (p i) (q i) (exp (-power b i)) (g-i) ∧
    Found Prod.snd (p i) (q i) (exp (-power b i)) (n-i)
  contrast : let i := max a d
    |Watch.time x i-log |p i-q i|-m| ≤ K

theorem combine (h₁ : Report Prod.fst x m b K L g a p q)
    (h₂ : Report Prod.snd x m b K L n d p q) (hg : split Prod.fst x y g)
    (hn : split Prod.snd x y n) (ha : slot b K m < min g n)
    (hh : ∀ i ∈ Icc L (slot b K m), Input x y i (p i) (q i) (power b i)) : Combined x m b K L g n a d p q := by
  have hu := max_le h₁.upper h₂.upper
  have ⟨ha',hd'⟩ := lt_min_iff.mp (hu.trans_lt ha)
  have hL := h₁.first.1.1.trans (le_max_left a d)
  have hs : g ≤ n → d ∈ successes Prod.fst b L p q := fun h =>
    ⟨h₂.first.1.1,(hh d ⟨h₂.first.1.1,h₂.upper⟩).earlier hg hn ((le_max_right a d).trans ha'.le) h h₂.first.1.2⟩
  have ht : n ≤ g → a ∈ successes Prod.snd b L p q := fun h =>
    ⟨h₁.first.1.1,(hh a ⟨h₁.first.1.1,h₁.upper⟩).earlier hn hg ((le_max_left a d).trans hd'.le) h h₁.first.1.2⟩
  have hb (h : g ≤ n) := h₁.first.2 (hs h)
  have hl (h : n ≤ g) := h₂.first.2 (ht h)
  have hj : max a d ∈ successes Prod.fst b L p q ∩ successes Prod.snd b L p q := by
    rcases le_total g n with h|h
    · rw [max_eq_right (hb h)]
      exact ⟨hs h,h₂.first.1⟩
    rw [max_eq_left (hl h)]
    exact ⟨h₁.first.1,ht h⟩
  refine ⟨h₁,h₂,hb,hl,⟨hj,fun _ hi => max_le (h₁.first.2 hi.1) (h₂.first.2 hi.2)⟩,
    hu.trans_lt ha,?_,?_⟩
  · exact ⟨(hh _ ⟨hL,hu⟩).index hg ha'.le hj.1.2,(hh _ ⟨hL,hu⟩).index hn hd'.le hj.2.2⟩
  dsimp only
  rcases le_total a d with h|h
  · rw [max_eq_right h]
    exact h₂.contrast
  rw [max_eq_left h]
  exact h₁.contrast

end
end Tidal.Alert
