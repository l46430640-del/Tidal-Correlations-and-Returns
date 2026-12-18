import Tidal.Sensor.Tail

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Pulse Residue
open scoped Classical Matrix

namespace Sensor
open BianchiIX

variable {ι : Type} {s : Scale ι} {A C : ℝ}
  {x p : ι → ℝ} {b : ∀ i, Logbook A C (x i)} {k : ι → ℕ}

theorem Aligned.step (h : Aligned s b k p) :
    Aligned s b (fun i => k i+1) (gaussMap ∘ p) ∧
    ∀ᶠ i in s.u, ⌊1/p i⌋₊ = (b i).length (k i) := by
  have h' := h.next
  obtain ⟨Y,hy⟩ := h'.base
  obtain ⟨h₁,h₂,h₃⟩ := same h' hy
  obtain ⟨e,X,m,r⟩ := h
  obtain ⟨hx,hp,_⟩ := same e m
  have hh : Read s (fun i => 1/p i-((b i).length (k i):ℝ)) (Y.q-1) := by
    have ht := (((Read.one s).div r hp.ne').eq_of_sub
      ((Read.one s).div hx hp.ne') rfl).add h₁
    rw [zero_add] at ht
    refine ht.congr ?_
    filter_upwards with i
    rw [(b i).chain.point.reciprocal,(b i).digits]
    ring
  have hd : ∀ᶠ i in s.u, ⌊1/p i⌋ = ((b i).length (k i):ℤ) := by
    filter_upwards [hh.positive h₂,hh.lt (Read.one s) h₃] with i hl hr
    rw [Int.floor_eq_iff,Int.cast_natCast]
    constructor <;> linarith
  refine ⟨⟨h',Y,hy,hh.congr ?_⟩,?_⟩
  · filter_upwards [hd] with i hi
    simp only [Function.comp_apply,gaussMap,Int.fract,hi,Int.cast_natCast]
  filter_upwards [hd] with i hi
  rw [← Int.floor_toNat,hi,Int.toNat_natCast]

theorem Aligned.block (h : Aligned s b k p) (n : ℕ) :
    ∀ᶠ i in s.u, ∀ j ≤ n, Deviation.bit (gaussMap^[j] (p i)) = (b i).word (k i+j) ∧
      Entropy.digit (p i) j = (b i).length (k i+j) := by
  induction n generalizing k p with
  | zero =>
    filter_upwards [h.bit,h.step.2] with i hi hd j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact ⟨hi,hd⟩
  | succ n ih =>
    obtain ⟨hf,hd⟩ := h.step
    filter_upwards [h.bit,hd,ih hf] with i hi hg he j hj
    cases j with
    | zero => exact ⟨hi,hg⟩
    | succ j =>
      rw [Entropy.digit,Function.iterate_succ_apply,Nat.add_succ,← Nat.succ_add]
      exact he j (Nat.succ_le_succ_iff.mp hj)

end Sensor

end
end Tidal.Letter
