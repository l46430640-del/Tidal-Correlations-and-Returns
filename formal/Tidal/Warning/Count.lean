import Tidal.Warning.Trials

open Set Filter Topology Real MeasureTheory
namespace Tidal.Warning
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

/-- The sets need not be measurable. Passing just one of them to its
measurable hull suffices for inclusion and exclusion. -/
theorem count {A : Fin 3 → Set ℝ} {J : Bool → Set ℝ}
    (h : ∀ b, ∀ ε ∈ J b, ∃ g, Separated b g ∧
      ∀ i j, g i ≠ g j → ε ∈ A i ∨ ε ∈ A j) :
    volume (J false) + volume (J true) ≤ volume (A 0) + volume (A 1) + volume (A 2) := by
  let B := toMeasurable volume (A 1)
  have hB : A 1 ⊆ B := subset_toMeasurable ..
  have h₀ : J false ⊆ A 0 ∪ B := by
    intro ε he
    obtain ⟨_,hs,he'⟩ := h _ ε he
    exact (he' 0 1 hs.1).imp_right (fun h => hB h)
  have h₁ : J true ⊆ (A 0 ∩ B) ∪ A 2 := by
    intro ε he
    obtain ⟨_,hs,he'⟩ := h _ ε he
    by_cases h₂ : ε ∈ A 2
    · exact .inr h₂
    obtain ⟨h₀,h₁⟩ := hs.2 rfl
    exact .inl ⟨(he' 0 2 h₀).resolve_right h₂,hB ((he' 1 2 h₁).resolve_right h₂)⟩
  refine le_trans (add_le_add (measure_mono h₀) ((measure_mono h₁).trans (measure_union_le ..))) ?_
  rw [← add_assoc,measure_union_add_inter _ (measurableSet_toMeasurable ..),measure_toMeasurable]

theorem frequent {S : Set ℝ} (hm : MeasurableSet S) (ρ : ℝ) (F : ℝ → Set ℝ)
    (h : ∀ E ⊆ S, 0 < volume E → ∀ t > 0, ∃ U ∈ Ioo (0:ℝ) t, ∃ J : Bool → Set ℝ,
      ENNReal.ofReal (3*ρ*U) ≤ volume (J false) + volume (J true) ∧
      ∃ l : Fin 3 → ℝ, (∀ j, l j ∈ E) ∧ ∀ e, ∀ ε ∈ J e, ε ∈ Ioo 0 U ∧
        ∃ g, Separated e g ∧ ∀ i j, g i ≠ g j → ε ∈ F (l i) ∨ ε ∈ F (l j)) :
    ∀ᵐ l ∂volume.restrict S, ∃ᶠ r in 𝓝[>] (0:ℝ),
      ENNReal.ofReal (ρ*r) ≤ volume (Ioo 0 r ∩ F l) := by
  let P (l r : ℝ) := ENNReal.ofReal (ρ*r) ≤ volume (Ioo 0 r ∩ F l)
  let E := {l | ¬(l ∈ S → ∃ᶠ r in 𝓝[>] (0:ℝ), P l r)}
  rw [ae_restrict_iff' hm,ae_iff]
  change volume E = 0
  by_contra hh
  have he : E ⊆ S := fun l hl => by_contra fun hn => hl (fun h => (hn h).elim)
  have hu (l) (hl : l ∈ E) : ∀ᶠ r in 𝓝[>] (0:ℝ), ¬P l r :=
    not_not.mp (fun ha => hl fun _ => ha)
  obtain ⟨H,hH,hp,t,ht,hr⟩ := Rival.freeze (pos_iff_ne_zero.mpr hh) hu
  obtain ⟨U,hU,J,hJ,l,hl,hj⟩ := h H (hH.trans he) hp t ht
  let A j := Ioo 0 U ∩ F (l j)
  have hb (j) : volume (A j) < ENNReal.ofReal (ρ*U) :=
    lt_of_not_ge (hr (l j) (hl j) U hU)
  have hs := ENNReal.add_lt_add (ENNReal.add_lt_add (hb 0) (hb 1)) (hb 2)
  rw [← two_mul,← add_one_mul,show (2+1:ℝ≥0∞) = 3 by norm_num,
    ← ENNReal.ofReal_ofNat (n := 3),← ENNReal.ofReal_mul (by norm_num),← mul_assoc] at hs
  refine (not_lt_of_ge (hJ.trans (count (A := A) ?_))) hs
  intro e ε hε
  obtain ⟨hr,g,hg,hd⟩ := hj e ε hε
  exact ⟨g,hg,fun i j hn => (hd i j hn).imp (fun ha => ⟨hr,ha⟩) (fun ha => ⟨hr,ha⟩)⟩

end
end Tidal.Warning
