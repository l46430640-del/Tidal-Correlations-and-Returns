import Tidal.Watch.Moving

open Set Filter Topology Real
namespace Tidal.Watch
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! The input set is a whole interval of irrational phases. There
are two independent ways of reading the future from this interval:
digits from the current phase, or bits starting one iterate later. -/

variable {x y r ε : ℝ} {n : ℕ} {ι : Type*}

theorem diameter (hx : Point x) (hy : Point y) (ha : Agree n x y) :
    |x-y| ≤ len x n := by
  have hh : IsPreconnected (cyl x n) :=
    isPreconnected_Ioo.image (branch x n)
      ((continuous_branch _ _ le_rfl).mono Ioo_subset_Icc_self)
  have hm := hy.mem n
  unfold cyl at hm
  rw [← same_word.mp ha] at hm
  have hv := measure_mono (μ := volume) (hh.ordConnected.uIcc_subset hm (hx.mem n))
  rwa [volume_interval,length,ENNReal.ofReal_le_ofReal_iff (len_pos _ _).le] at hv

structure Readout (F : ℝ → ℕ → ι) : Prop where
  fixed : ∀ x y n, Point x → Point y → Agree n x y → Bits x y (n+1) → ∀ i < n, F x i = F y i
  split : ∀ x n, Point x → ∃ y, Point y ∧ Agree n x y ∧ ∃ i ≤ n, F x i ≠ F y i

def future (x : ℝ) (i : ℕ) := bit (gaussMap^[i+1] x)

theorem extension (x : ℝ) (n : ℕ) (d : ℕ+) :
    ∃ y, Point y ∧ Agree n x y ∧ digit y n = d := by
  let a := fun i => if i < n then digits x i else d
  refine ⟨gaussCode a,⟨⟨gaussCode_pos _,gaussCode_lt_one _⟩,gaussCode_irrational _⟩,?_,?_⟩
  · intro i hi
    rw [digits_code,show a i = digits x i from if_pos hi]
  rw [digit_code,show a n = d from if_neg (lt_irrefl _)]

theorem two_tails (x : ℝ) (n : ℕ) :
    ∃ y z, Point y ∧ Point z ∧ Agree n x y ∧ Agree n x z ∧ digit y n ≠ digit z n ∧
      bit (gaussMap^[n] y) ≠ bit (gaussMap^[n] z) := by
  obtain ⟨y,hy,ha,hd⟩ := extension x n 1
  obtain ⟨z,hz,hb,he⟩ := extension x n 3
  norm_num at hd he
  have ht : (1:ℝ)/3 < median ∧ median < 1/2 := by
    unfold median
    constructor <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤2),sqrt_nonneg (2:ℝ)]
  have h1 : ¬gaussMap^[n] y < median := by
    have hu := hy.reciprocal n
    rw [hd,Nat.cast_one] at hu
    have hg : 1/gaussMap^[n] y < 2 := by linarith [(hy.iter (n+1)).1.2]
    rw [div_lt_iff₀ (hy.iter n).1.1] at hg
    linarith [ht.2]
  have h2 : gaussMap^[n] z < median := by
    have hu := hz.reciprocal n
    rw [he] at hu
    push_cast at hu
    have hg : 3 < 1/gaussMap^[n] z := by linarith [(hz.iter (n+1)).1.1]
    rw [lt_div_iff₀ (hz.iter n).1.1] at hg
    linarith [ht.1]
  exact ⟨y,z,hy,hz,ha,hb,by omega,by simp only [bit,decide_eq_false h1,decide_eq_true h2]; decide⟩

theorem digit_read : Readout digit := by
  constructor
  · intro x y n hx hy ha _ i hi
    rw [← hx.nat_digit,← hy.nat_digit,ha _ hi]
  intro x n _
  obtain ⟨y,z,hy,hz,ha,hb,he,_⟩ := two_tails x n
  rcases ne_or_eq (digit x n) (digit y n) with h|h
  · exact ⟨y,hy,ha,n,le_rfl,h⟩
  exact ⟨z,hz,hb,n,le_rfl,by rwa [h]⟩

theorem bit_read : Readout future := by
  constructor
  · intro x y n _ _ _ hb i hi
    exact hb (i+1) (by omega)
  intro x n _
  obtain ⟨y,z,hy,hz,ha,hb,_,he⟩ := two_tails x (n+1)
  rcases ne_or_eq (future x n) (future y n) with h|h
  · exact ⟨y,hy,ha.mono (Nat.le_succ n),n,le_rfl,h⟩
  exact ⟨z,hz,hb.mono (Nat.le_succ n),n,le_rfl,by rw [h]; exact he⟩

def input (r ε : ℝ) := {y | Point y ∧ |r-y| ≤ 2*ε}
def disputed (F : ℝ → ℕ → ι) (r ε : ℝ) :=
  {i | ∃ x ∈ input r ε, ∃ y ∈ input r ε, F x i ≠ F y i}
def common (F : ℝ → ℕ → ι) (r ε : ℝ) := sInf (disputed F r ε)

variable {F : ℝ → ℕ → ι}

theorem correct (hx : x ∈ input r ε) (hy : y ∈ input r ε) (hn : n < common F r ε) :
    F x n = F y n :=
  by_contra fun h => hn.not_ge (Nat.sInf_le (show n ∈ disputed F r ε from ⟨x,hx,y,hy,h⟩))

theorem Readout.diff (hf : Readout F) (hx : Point x) (hr : |r-x| ≤ 3/2*ε)
    (hs : len x n ≤ ε/2) :
    ∃ i ≤ n, i ∈ disputed F r ε := by
  have hp := (len_pos x n).trans_le hs
  obtain ⟨y,hy,ha,i,hi,hh⟩ := hf.split x n hx
  have hd := (diameter hx hy ha).trans hs
  exact ⟨i,hi,x,⟨hx,by linarith⟩,y,⟨hy,by linarith [abs_sub_le r x y]⟩,hh⟩

end
end Tidal.Watch
