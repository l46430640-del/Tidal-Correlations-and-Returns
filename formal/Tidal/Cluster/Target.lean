import Tidal.Spelling.Interior
import Tidal.Cluster.Stencil

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open Fresh (spell)
open scoped Classical ENNReal

/-- At the length split the other record starts with digit 3.
It then matches the desired word and continues with q+1 ones. -/
def strip (v : ℕ → Bool) (s q : ℕ) :=
  Ioo (1/4:ℝ) (1/3) ∩ gaussMap ⁻¹' (spell v s ∩ gaussMap^[s] ⁻¹' spell bright (q+1))

variable {x : ℝ} {v : ℕ → Bool} {s q n : ℕ}

theorem strip_size (v : ℕ → Bool) (s q : ℕ) :
    Spelling.mass v s*(7/20:ℝ)^(q+1)/(24*48*2) ≤ phase.real (strip v s q) := by
  have hm := Fresh.measurable_spell bright (q+1)
  refine le_trans ?_ (Spelling.three ((Fresh.measurable_spell v s).inter
    ((measurable_gaussMap.iterate s) hm)))
  have he := (Spelling.product v s hm).1
  have hh := mul_le_mul_of_nonneg_left (Spelling.mass_bounds bright (q+1)).1
    (Spelling.positive v s).le
  unfold Spelling.mass at hh he ⊢
  linarith only [he,hh]

theorem strip_open (ht : x ∈ strip v s q) (hx : Base x) :
    ∃ r > (0:ℝ), ∀ y, Point y → |x-y| ≤ r → y ∈ strip v s q := by
  obtain ⟨r,hr,he,hn⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and
    ((hx.prefix 1).and ((depth_top x).eventually (eventually_gt_atTop (1+s+q))))).exists
  obtain ⟨⟨hl,hu⟩,h₁,h₂⟩ := ht
  have h : 0 < min r (min ((x-1/4)/2) ((1/3-x)/2)) :=
    lt_min hr (lt_min (half_pos (sub_pos.mpr hl)) (half_pos (sub_pos.mpr hu)))
  refine ⟨_,h,?_⟩
  intro y hy hd
  obtain ⟨hd,hh⟩ := le_min_iff.mp hd
  obtain ⟨hh₁,hh₂⟩ := le_min_iff.mp hh
  have ha := (he _ hy (by simpa using hd)).2
  refine ⟨⟨by linarith [(abs_le.mp hd).2,(le_abs_self (x-y)).trans hh₁],
    by linarith [(neg_le_abs (x-y)).trans hh₂]⟩,?_,?_⟩
  · intro i hi
    have he : Subsequence.letter x (1+i) = Subsequence.letter y (1+i) := ha _ (by omega)
    rw [Subsequence.letter_tail,Subsequence.letter_tail,Function.iterate_one] at he
    exact he.symm.trans (h₁ i hi)
  intro i hi
  have he : Subsequence.letter x (1+(s+i)) = Subsequence.letter y (1+(s+i)) := ha _ (by omega)
  rw [Subsequence.letter_tail,Subsequence.letter_tail _ 1,Function.iterate_one,
    Subsequence.letter_tail,Subsequence.letter_tail] at he
  exact he.symm.trans (h₂ i hi)

structure Match (v : ℕ → Bool) (s q n : ℕ) (x : ℝ) : Prop where
  start : digit x n = 3
  word : ∀ i < s, Letter.bits x (n+1+i) = v i
  endRun : ∀ i ≤ q, Letter.bits x (n+(s+1)+i) = true

theorem matched (ht : gaussMap^[n] x ∈ strip v s q) : Match v s q n x := by
  obtain ⟨⟨hl,hu⟩,h₁,h₂⟩ := ht
  constructor
  · have hp : 0 < gaussMap^[n] x := lt_trans (by norm_num) hl
    rw [digit,Nat.floor_eq_iff (by positivity),Nat.cast_ofNat,le_div_iff₀ hp,div_lt_iff₀ hp]
    constructor <;> linarith
  · intro i hi
    change Subsequence.letter x _ = _
    rw [Subsequence.letter_tail,Function.iterate_succ_apply']
    exact h₁ i hi
  intro i hi
  change Subsequence.letter x _ = _
  rw [show n+(s+1)+i = n+1+(s+i) by omega,Subsequence.letter_tail,
    Function.iterate_succ_apply',Subsequence.letter_tail]
  exact h₂ i (Nat.lt_succ_of_le hi)

end
end Tidal.Cluster
