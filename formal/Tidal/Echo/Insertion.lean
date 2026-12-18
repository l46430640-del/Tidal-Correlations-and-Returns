import Tidal.Echo.Flexible
import Tidal.Science.Logbook
import Tidal.Fluctuation.Cut

open Set Filter Topology Real
namespace Tidal.Echo
noncomputable section
open BianchiIX MeasureTheory Entropy
open Deviation (bit median)
open scoped Classical ENNReal

open Letter (bits)
open Mixing (J)
open Fluctuation (mark)

def Trace (a r : ℕ) (U V : ℕ → Bool) (D E : ℕ → ℕ) :=
  let j := a+(r-1)
  (D j + 1 = E j ∨ E j + 1 = D j) ∧
    (∀ i, i ≠ j → D i = E i) ∧
    ∀ i, U i ≠ V i ↔ a ≤ i ∧ i < a+r

def Good (x : ℝ) := x ∈ J ∧ x ≠ median
def add (d : ℕ) (x : ℝ) := gaussInv d x
def letter (d : ℕ) (b : Bool) := if d = 1 then false else if d = 2 then !b else true

variable {x y z : ℝ} {d a r : ℕ}

theorem step (hd : 1 ≤ d) (hx : x ∈ J) :
    add d x ∈ J ∧ digit (add d x) 0 = d ∧ gaussMap (add d x) = x := by
  refine ⟨gaussWord_mem_open_unit [d] (by simpa) hx,?_,gaussMap_gaussInv_nat hx hd⟩
  simp only [digit,Function.iterate_zero_apply,add,gaussInv,one_div,inv_inv]
  exact (Nat.floor_eq_iff (by linarith [hx.1,Nat.cast_nonneg (α := ℝ) d])).mpr
    ⟨le_add_of_nonneg_right hx.1.le,add_lt_add_right hx.2 _⟩

theorem side (hd : 1 ≤ d) (hx : Good x) :
    Good (add d x) ∧ bit (add d x) = letter d (bit x) := by
  have hm := (step hd hx.1).1
  have ha : 1/add d x = d+x := by simp [add,gaussInv]
  have hb : add d x < median ↔ 2+median < d+x := by
    rw [← one_div_lt_one_div mark.1 hm.1,ha,mark.2.2]
  have hc : median < add d x ↔ d+x < 2+median := by
    rw [← one_div_lt_one_div hm.1 mark.1,ha,mark.2.2]
  have hl := hx.1.1
  have hu := hx.1.2
  rcases (show d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with rfl | rfl | ht
  · have h : median < add 1 x := hc.mpr (by norm_num; linarith [mark.1])
    exact ⟨⟨hm,h.ne'⟩,by simp [bit,letter,h.not_gt]⟩
  · rcases hx.2.lt_or_gt with h|h
    · have he : median < add 2 x := hc.mpr (by norm_num; exact h)
      exact ⟨⟨hm,he.ne'⟩,by simp [bit,letter,he.not_gt,h]⟩
    have he : add 2 x < median := hb.mpr (by norm_num; exact h)
    exact ⟨⟨hm,he.ne⟩,by simp [bit,letter,he,h.not_gt]⟩
  have hh : (3:ℝ) ≤ d := by exact_mod_cast ht
  have he := hb.mpr (by linarith [mark.2.1])
  exact ⟨⟨hm,he.ne⟩,by simp [bit,letter,he,show d ≠ 1 by omega,show d ≠ 2 by omega]⟩

theorem three (hz : z ∈ J) : Good (add 3 z) ∧ bit (add 3 z) = true := by
  have hm := (step (show 1 ≤ 3 by decide) hz).1
  have hg : add 3 z < median := by
    rw [← one_div_lt_one_div mark.1 hm.1,mark.2.2]
    simp [add,gaussInv]
    linarith [hz.1,mark.2.1]
  exact ⟨⟨hm,hg.ne⟩,decide_eq_true hg⟩

theorem next_digit (x : ℝ) (i : ℕ) : digit x (i+1) = digit (gaussMap x) i :=
  by simp [digit,Function.iterate_succ_apply]

theorem next_bit (x : ℝ) (i : ℕ) : bits x (i+1) = bits (gaussMap x) i :=
  by simp [bits,Function.iterate_succ_apply]

def Pulse (a r : ℕ) (x y : ℝ) := Trace a r (bits x) (bits y) (digit x) (digit y)

theorem Pulse.symm (h : Pulse a r x y) : Pulse a r y x :=
  ⟨h.1.symm,fun i hi => (h.2.1 i hi).symm,
    fun i => (not_congr eq_comm).trans (h.2.2 i)⟩

theorem Pulse.distinct (h : Pulse a r x y) : x ≠ y := by
  rintro rfl
  have := h.1
  omega

theorem prepend (hd : 1 ≤ d) (hx : x ∈ J) (hy : y ∈ J)
    {b s : ℕ} (h : Pulse a r x y)
    (hl : b+(s-1) = a+(r-1)+1)
    (h0 : bit (add d x) ≠ bit (add d y) ↔ b = 0 ∧ 0 < s)
    (hb : ∀ i, a ≤ i ∧ i < a+r ↔ b ≤ i+1 ∧ i+1 < b+s) :
    Pulse b s (add d x) (add d y) := by
  obtain ⟨_,ha,he⟩ := step hd hx
  obtain ⟨_,hc,hf⟩ := step hd hy
  refine ⟨?_,?_,?_⟩
  · rw [hl,next_digit,next_digit,he,hf]
    exact h.1
  · rintro (_|i) hi
    · exact ha.trans hc.symm
    rw [next_digit,next_digit,he,hf]
    exact h.2.1 i (by omega)
  rintro (_|i)
  · exact h0.trans (by omega)
  rw [next_bit,next_bit,he,hf]
  exact (h.2.2 i).trans (hb i)

theorem guard (hd : 1 ≤ d) (hx : Good x) (hy : Good y) (h : Pulse a r x y)
    (he : bit (add d x) = bit (add d y)) : Pulse (a+1) r (add d x) (add d y) :=
  prepend hd hx.1 hy.1 h (by omega) (by simp [he]) (by intro; omega)

theorem extend {w : List ℕ} (hw : Legal w) (hx : Good x) (hy : Good y)
    (h : Pulse a r x y) (he : bit x = bit y) :
    Good (gaussWord w x) ∧ Good (gaussWord w y) ∧ bit (gaussWord w x) = bit (gaussWord w y) ∧
      Pulse (a+w.length) r (gaussWord w x) (gaussWord w y) := by
  induction w with
  | nil => exact ⟨hx,hy,he,h⟩
  | cons d w ih =>
    obtain ⟨hu,hv,hb,hp⟩ := ih (fun i hi => hw i (by simp [hi]))
    have hd := hw d (by simp)
    have hl := side hd hu
    have hr := side hd hv
    have hc := hl.2.trans ((congrArg (letter d) hb).trans hr.2.symm)
    refine ⟨hl.1,hr.1,hc,?_⟩
    rw [List.length_cons,← Nat.add_assoc]
    exact guard hd hu hv hp hc

end
end Tidal.Echo
