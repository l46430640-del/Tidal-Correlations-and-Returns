import Tidal.Scale.Order

open Set Filter Topology Real
namespace Tidal.Scale
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)

variable {A σ l m x ε : ℝ} {E : Set ℝ} {f : ℝ → ℝ} {r s : ℕ → ℕ} {n : ℕ}

def width (r : ℕ → ℕ) (i : ℕ) :=
  gaussPrefixLength (fun j => ⟨max 1 (r j),by omega⟩) i

theorem width_eq (x : ℝ) (i : ℕ) : width (digit x) i = len x i := rfl

theorem integer_test (r : ℕ → ℕ) (ε : ℝ) (i : ℕ) :
    7 * width r i ≤ 20 * ε ↔
      let q := gaussDenoms (fun j => ⟨max 1 (r j),by omega⟩) i
      7 ≤ 20 * ε * (q.1 * (q.1 + q.2)) := by
  dsimp only
  obtain ⟨h₁,h₂,_⟩ := gaussDenoms_bounds (fun j => ⟨max 1 (r j),by omega⟩) i
  have hp := zero_lt_one.trans_le h₁
  unfold width gaussPrefixLength
  rw [mul_one_div,div_le_iff₀ (mul_pos hp (add_pos_of_pos_of_nonneg hp h₂))]

theorem width_congr (h : ∀ i < n, r i = s i) : width r n = width s n := by
  let p (t : ℕ → ℕ) (i : ℕ) : ℕ+ := ⟨max 1 (t i),by omega⟩
  have he : digitPrefix (p r) n = digitPrefix (p s) n := by
    apply List.map_congr_left
    intro i hi
    simp only [p,h _ (List.mem_range.mp hi)]
  apply (ENNReal.ofReal_eq_ofReal_iff (gaussPrefixLength_pos (p r) n).le
    (gaussPrefixLength_pos (p s) n).le).mp
  rw [← volume_gaussCylinder_prefix,← volume_gaussCylinder_prefix,he]

def report (r : ℕ → ℕ) (e : ℕ → ℝ) := sInf {i | 7 * width r i ≤ 20 * e i}

def bell (r : ℕ → ℕ) (ε : ℝ) := report r fun _ => ε

structure Local (r s : ℕ → ℕ) (ε : ℝ) : Prop where
  size : let n := Echo.firstLength r s
         ε / width r n ≤ 32/93 ∧ 4/11 ≤ ε / width r (n+3)
  sound : First (fun i => 7 * width r i ≤ 20 * ε) (bell r ε)
  range : bell r ε ∈ Icc (Echo.firstLength r s+1) (Echo.firstLength r s+3)
  varying : ∀ e : ℕ → ℝ, (∀ i, |e i-ε| ≤ ε/64) →
    First (fun i => 7 * width r i ≤ 20 * e i) (report r e) ∧
    report r e ∈ Icc (Echo.firstLength r s+1) (Echo.firstLength r s+3)

/-- The contrast may be rounded independently at every test. -/
theorem varying (hp : ε ≤ 32/93 * len x n) (hq : 4/11 * len x (n+3) ≤ ε)
    (e : ℕ → ℝ) (he : ∀ i, |e i-ε| ≤ ε/64) :
    First (fun i => 7 * width (digit x) i ≤ 20 * e i) (report (digit x) e) ∧
    report (digit x) e ∈ Icc (n+1) (n+3) := by
  let B := {i | 7 * width (digit x) i ≤ 20 * e i}
  have hB : n+3 ∈ B := by
    change 7 * len x (n+3) ≤ _
    linarith only [hq,(abs_le.mp (he (n+3))).1,len_pos x (n+3)]
  have hb := Nat.sInf_mem (show B.Nonempty from ⟨_,hB⟩)
  refine ⟨⟨hb,fun _ hi hx => hi.not_ge (Nat.sInf_le (s := B) hx)⟩,
    Nat.succ_le_iff.mpr (lt_of_not_ge fun hi => ?_),Nat.sInf_le hB⟩
  change 7 * len x (sInf B) ≤ _ at hb
  change sInf B ≤ n at hi
  linarith only [hp,hb,(abs_le.mp (he (sInf B))).2,len_mono x hi,len_pos x n]

theorem Calibrated.gap (h : Calibrated A σ E f) (ht : error A ≤ 1/32) (hl : l ∈ E)
    (hm : m ∈ E) : 93/32 * |m-l| ≤ |f l-f m| ∧ |f l-f m| ≤ 33/8 * |m-l| := by
  have hv := abs_le.mp ((h.absolute hl hm).trans (mul_le_mul_of_nonneg_right ht (abs_nonneg _)))
  obtain ⟨ha,hb⟩ := coord_bounds (Ioo_subset_Icc_self (h.2.2 _ hm).1.1)
    (Ioo_subset_Icc_self (h.2.2 _ hl).1.1)
  rw [abs_sub_comm (f l)]
  constructor <;> linarith only [ha,hb,hv.1,hv.2]

/-- A single record and the amplitude suffice to date the two-record
split to one era, with no asymptotic qualification. -/
theorem Calibrated.localize (h : Calibrated A σ E f) (ht : error A ≤ 1/32)
    (hl : l ∈ E) (hm : m ∈ E) (he : l ≠ m) :
    Local (digit (f l)) (digit (f m)) |m-l| := by
  have hs := h.separation hl hm he
  obtain ⟨ha,hd⟩ := hs.near.spec
  obtain ⟨hu,hv⟩ := h.gap ht hl hm
  let n := splitAt (f l) (f m)
  have hp : |m-l| ≤ 32/93 * len (f l) n := by
    have hm : |f l-f m| ≤ len (f l) n := Watch.diameter hs.left hs.right ha
    linarith only [hm,hu]
  have hq : 4/11 * len (f l) (n+3) ≤ |m-l| := by
    have hr := protected_sum hs.left hs.right hd.1
    unfold n
    linarith only [hr,hv,len_pos (f m) (splitAt (f l) (f m)+3)]
  obtain ⟨h₁,h₂⟩ := varying hp hq (fun _ => |m-l|) (by
    intro i; rw [sub_self,abs_zero]; positivity)
  exact ⟨⟨(div_le_iff₀ (len_pos ..)).mpr hp,(le_div_iff₀ (len_pos ..)).mpr hq⟩,
    h₁,h₂,varying hp hq⟩

abbrev Decision := ℝ → (ℕ → Bool) → (ℕ → ℕ) → ℕ → Prop

/-- A test at i may use i+k counts, and even the whole bit record. -/
def Uses (k : ℕ) (test : Decision) :=
  ∀ ε u r s i, (∀ j < i+k, r j = s j) → (test ε u r i ↔ test ε u s i)

def Timely (b : ℕ) (test : Decision) (ε : ℝ) (u : ℕ → Bool) (r s : ℕ → ℕ) :=
  ∃ i, First (test ε u r) i ∧ i ∈ Icc (Echo.firstLength r s+1) (Echo.firstLength r s+b)

def rule : Decision := fun ε _ r i => 7 * width r i ≤ 20 * ε

theorem only_counts : Uses 0 rule := by
  intro ε u r s i h
  rw [rule,rule,width_congr (n := i) h]

theorem Local.timely (h : Local r s ε) (u : ℕ → Bool) :
    Timely 3 rule ε u r s := ⟨_,h.sound,h.range⟩

end
end Tidal.Scale
