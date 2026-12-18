import Tidal.Spelling.Step

open Set Filter Topology Real MeasureTheory
namespace Tidal.Guess
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Spelling
open Subsequence (letter)
open Echo (splitAt)
open Alternation (approx)

variable {P a b x : ℝ}

private theorem midpoint (hx : 0 ≤ x) : approx 4 (2+x) ≤ 1/(1.5+x) := by
  unfold approx
  have hh : 0 ≤ 4*(2*(2+x)-1)^2 := by positivity
  field_simp
  linarith

/-- Given a leading one, either prescribed next bit occupies at most
65.6 percent of its interval, uniformly over the complete digit past. -/
private theorem ratio (hp : P ∈ Icc (0:ℝ) 1)
    (hs : a = P+0.4142 ∧ b = P+1 ∨ a = P+1 ∧ b = P+1.415) :
    (b-a)/2*(approx 4 (2+a)+approx 4 (2+b)) ≤ 0.656*(1/(2+median+P)) := by
  have hv := hp.1
  have hm := threshold.1.1
  have hn := threshold.1.2
  have hb : 0 < 2+median+P := by linarith
  have ha : 0 ≤ a := by rcases hs with h|h <;> linarith [h.1]
  have ht : a ≤ b := by rcases hs with h|h <;> linarith [h.1,h.2]
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (midpoint ha) (midpoint (ha.trans ht))) (by linarith : 0 ≤ (b-a)/2)) ?_
  have hi {x r : ℝ} (hx : 0 ≤ x) (hr : 2+median+P ≤ r*(1.5+x)) :
      1/(1.5+x) ≤ r*(1/(2+median+P)) := by
    field_simp
    linarith
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hu := hi (r := 1.262) ha (by linarith)
    have hl := hi (r := 0.976) (ha.trans ht) (by linarith [hp.2])
    rw [show P+1-(P+0.4142) = 0.5858 by ring]
    linarith only [hu,hl,one_div_pos.mpr hb]
  have hu := hi (r := 1) ha (by linarith)
  have hl := hi (r := 1) (ha.trans ht) (by linarith)
  rw [show P+1.415-(P+1) = 0.415 by ring]
  linarith only [hu,hl,one_div_pos.mpr hb]

theorem next_area (hp : P ∈ Icc (0:ℝ) 1) (v : Bool) :
    ∃ U : Set ℝ, volume U ≤ ENNReal.ofReal (0.656*(1/(2+median+P))) ∧
      ∀ t : ℝ, Point t → t < median → bit (gaussMap t) = v → 1/(1/t+P) ∈ U := by
  let a := if v then P+1 else P+0.4142
  let b := if v then P+1.415 else P+1
  have he : a = P+0.4142 ∧ b = P+1 ∨ a = P+1 ∧ b = P+1.415 := by
    cases v <;> simp [a,b]
  have ha : 0 ≤ a := by rcases he with h|h <;> linarith [h.1,hp.1]
  have hb : a ≤ b := by rcases he with h|h <;> linarith [h.1,h.2]
  refine ⟨slices a b,(slice_size ha hb).trans (ENNReal.ofReal_le_ofReal (ratio hp he)),?_⟩
  intro t ht hh ht'
  have h := one_div_lt_one_div_of_lt ht.1.1 hh
  rw [Fluctuation.mark.2.2] at h
  have hd : 1/t = digit t 0+gaussMap t := ht.reciprocal 0
  have hu : gaussMap t ∈ Ioo (0:ℝ) 1 := (ht.iter 1).1
  have hv : ∃ i : ℕ, 2+a+i ≤ 1/t+P ∧ 1/t+P ≤ 2+b+i := by
    cases v with
    | true =>
      have hs : gaussMap t < median := of_decide_eq_true ht'
      have hj : 2 < digit t 0 := by exact_mod_cast (show (2:ℝ) < digit t 0 by linarith)
      obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 3 ≤ digit t 0 from hj)
      rw [hi,Nat.cast_add,Nat.cast_ofNat] at hd
      simp only [a,b,if_true]
      exact ⟨i,by linarith [hu.1],by linarith [threshold.1.2]⟩
    | false =>
      have hs : median ≤ gaussMap t := le_of_not_gt (of_decide_eq_false ht')
      have hj : 1 < digit t 0 := by
        exact_mod_cast (show (1:ℝ) < digit t 0 by linarith [hu.2,threshold.1.1])
      obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 2 ≤ digit t 0 from hj)
      rw [hi,Nat.cast_add,Nat.cast_ofNat] at hd
      simp only [a,b,Bool.false_eq_true,if_false]
      exact ⟨i,by linarith [threshold.1.1],by linarith [hu.2]⟩
  obtain ⟨i,hi,hj⟩ := hv
  have hx : 0 < 2+a+i := by positivity
  exact mem_iUnion.mpr ⟨i,one_div_le_one_div_of_le (hx.trans_le hi) hj,
    one_div_le_one_div_of_le hx hi⟩

end
end Tidal.Guess
