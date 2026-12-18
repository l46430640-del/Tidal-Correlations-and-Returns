import Tidal.Cluster.Slice

open Set Filter Topology Real MeasureTheory
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Fresh (spell)
open Subsequence (letter)

def shade (v : ℕ → Bool) (s : ℕ) (b : Bool) :=
  core (spell v s) ∩ {x | letter x (s+1) = b}

variable {x y z δ T : ℝ} {s n a : ℕ} {C : Set ℝ} {v : ℕ → Bool} {b : Bool}

theorem shade_open (ht : x ∈ core (spell v s)) (hx : Base x) :
    ∃ r > (0:ℝ), ∃ b, ∀ y, Point y → |x-y| ≤ r → y ∈ shade v s b := by
  obtain ⟨r,hr,he,hn⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and
    ((hx.prefix 1).and ((depth_top x).eventually (eventually_gt_atTop (s+1))))).exists
  obtain ⟨⟨hl,hu⟩,h₁⟩ := ht
  have h : 0 < min r (min ((x-1/100000000)/2) ((1/10000-x)/2)) :=
    lt_min hr (lt_min (half_pos (sub_pos.mpr hl)) (half_pos (sub_pos.mpr hu)))
  refine ⟨_,h,letter x (s+1),?_⟩
  intro y hy hd
  obtain ⟨hd,hh⟩ := le_min_iff.mp hd
  obtain ⟨hh₁,hh₂⟩ := le_min_iff.mp hh
  have ha := (he _ hy (by simpa using hd)).2
  refine ⟨⟨⟨by linarith [(le_abs_self (x-y)).trans hh₁],
    by linarith [(neg_le_abs (x-y)).trans hh₂]⟩,?_⟩,(ha _ (Nat.lt_succ_of_lt hn)).symm⟩
  intro i hi
  have he : letter x (1+i) = letter y (1+i) := ha _ (by omega)
  rw [Subsequence.letter_tail,Subsequence.letter_tail,Function.iterate_one] at he
  exact he.symm.trans (h₁ i hi)

def dust (p : ℝ) := p/10^14

/-- Almost the entire band can be used, since the bit after the
matched word may depend on the amplitude. -/
structure Band (v : ℕ → Bool) (s : ℕ) (δ : ℝ) (C : Set ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ dust (Spelling.mass v s)
  small : 65536*δ ≤ 1/100000000
  sub : C ⊆ Ioo (1/100000000:ℝ) (1/10000)
  size : (9996/100000000)*Spelling.mass v s ≤ phase.real C
  color : ∀ x ∈ C, ∃ b, ∀ y, Point y → |x-y| ≤ 65536*δ → y ∈ shade v s b

theorem bands (v : ℕ → Bool) (s : ℕ) :
    dust (Spelling.mass v s) ∈ Ioc (0:ℝ) (1/200000) ∧ ∃ δ C, Band v s δ C := by
  let d := dust (Spelling.mass v s)
  have hp := Spelling.positive v s
  have hd : 0 < d := by unfold d dust; positivity
  have he : d ≤ 1/200000 := by unfold d dust; linarith only [Spelling.ceiling v s]
  have hh : (9996/100000000)*Spelling.mass v s < phase.real (core (spell v s)) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right (by norm_num) hp)
      (core_size (Fresh.measurable_spell v s))
  obtain ⟨r,hr,C,_,hm,hb⟩ := Spelling.portions (shade v s) (by positivity) hh (fun _ => shade_open)
  let δ := min d (min (r/65536) (1/(100000000*65536)))
  have hδ : 0 < δ := lt_min hd (lt_min (by positivity) (by norm_num))
  have hδ' : δ ≤ min (r/65536) (1/(100000000*65536)) := min_le_right ..
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hδ'
  refine ⟨⟨hd,he⟩,δ,C ∩ Ioo (1/100000000:ℝ) (1/10000),hδ,min_le_left ..,by linarith only [h₂],
    inter_subset_right,hm.trans ?_,?_⟩
  · apply Spelling.mono
    filter_upwards [point_ae] with x hx hc
    obtain ⟨_,hi⟩ := hb _ hc
    exact ⟨hc,(hi x hx (by simpa using hr.le)).1.1⟩
  rintro x ⟨hx,_⟩
  obtain ⟨b,hh⟩ := hb x hx
  exact ⟨b,fun _ hy hu => hh _ hy (hu.trans (by linarith only [h₁]))⟩

theorem shade_digit (ht : gaussMap^[n] x ∈ shade v s b) :
    digit x n ∈ Ico 3 100000000 := by
  obtain ⟨hl,hu⟩ := ht.1.1
  have hp : 0 < gaussMap^[n] x := lt_trans (by norm_num) hl
  refine ⟨Nat.le_floor ?_,(Nat.floor_lt (by positivity : 0 ≤ 1/gaussMap^[n] x)).mpr ?_⟩
  · rw [Nat.cast_ofNat,le_div_iff₀ hp]
    linarith
  rw [Nat.cast_ofNat,div_lt_iff₀ hp]
  linarith

end
end Tidal.Cluster
