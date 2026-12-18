import Tidal.Subsequence.Turns
import Tidal.Entropy.Shannon

open Set Filter Topology Real
namespace Tidal.Fresh
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Mixing
open Subsequence (Alike letter)
open scoped ENNReal Classical

/-- The target may be any string, without a typicality assumption. -/
def spell (u : ℕ → Bool) (k : ℕ) := {y : ℝ | ∀ i < k, letter y i = u i}

theorem cons (u : ℕ → Bool) (k : ℕ) :
    spell u (k+1) = {y | bit y = u 0 ∧ gaussMap y ∈ spell (fun i => u (i+1)) k} := by
  ext y
  constructor
  · intro h
    exact ⟨h 0 (by omega),fun i hi => by
      simpa only [letter,Function.iterate_succ_apply] using h (i+1) (by omega)⟩
  rintro ⟨h,ha⟩ (_|i) hi
  · exact h
  simpa only [letter,Function.iterate_succ_apply] using ha i (by omega)

theorem measurable_spell (u : ℕ → Bool) (k : ℕ) : MeasurableSet (spell u k) := by
  induction k generalizing u with
  | zero => simp [spell]
  | succ k ih =>
    rw [cons]
    exact (measurableSet_eq_fun mbit measurable_const).inter (measurable_gaussMap (ih _))

theorem alike (u : ℕ → Bool) (k : ℕ) (x y : ℝ) (h : Alike x y) :
    x ∈ spell u k ↔ y ∈ spell u k := by
  cases k with
  | zero => simp [spell]
  | succ k => simp only [cons,mem_ofPred_eq,h.1,h.2]

/-- Both bounds now follow by stripping the first bit and conditioning
on the remaining string, one bit at a time. -/
theorem spell_mass (u : ℕ → Bool) (k : ℕ) :
    γ.real (spell u k) ∈ Icc ((7/20:ℝ)^k) ((13/20:ℝ)^k) := by
  induction k generalizing u with
  | zero => simp [spell]
  | succ k ih =>
    let A := spell (fun i => u (i+1)) k
    let B (b : Bool) := {x | bit x = b ∧ gaussMap x ∈ A}
    have ha : MeasurableSet A := measurable_spell _ _
    have hb (b) : MeasurableSet (B b) :=
      (measurableSet_eq_fun mbit measurable_const).inter (measurable_gaussMap ha)
    have h (b) : 7/20 * γ.real A ≤ γ.real (B b) :=
      Subsequence.repeat_chance A ha b (alike _ _)
    have hd : Disjoint (B (u 0)) (B (!u 0)) :=
      disjoint_left.mpr fun x hx hy => by
        have hne : ∀ b : Bool, b ≠ !b := by decide
        exact hne _ (hx.1.symm.trans hy.1)
    have he : B (u 0) ∪ B (!u 0) = gaussMap ⁻¹' A := by
      ext x
      cases u 0 <;> cases ht : bit x <;> simp [B,ht]
    have hs : γ.real (B (u 0)) + γ.real (B (!u 0)) = γ.real A := by
      rw [← measureReal_union hd (hb _),he,measureReal_def,
        measurePreserving_gaussMap.measure_preimage ha.nullMeasurableSet]
      rfl
    obtain ⟨hl,hr⟩ := ih (fun i => u (i+1))
    rw [cons,pow_succ,pow_succ]
    change γ.real (B (u 0)) ∈ _
    change _ ≤ γ.real A at hl
    change γ.real A ≤ _ at hr
    constructor <;> linarith only [hl,hr,hs,h (u 0),h (!u 0)]

theorem spell_length (u : ℕ → Bool) (k : ℕ) :
    phase (spell u k) ≤ ENNReal.ofReal (2*(13/20:ℝ)^k) := by
  refine (equivalent.1 _).trans ?_
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  exact mul_le_mul_right ((ofReal_measureReal (measure_ne_top γ _)).symm.le.trans
    (ENNReal.ofReal_le_ofReal (spell_mass u k).2)) _

end
end Tidal.Fresh
