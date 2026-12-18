import Tidal.Science.Spacetime

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! A common section of log expansion rates. Almost every selected
rate is a base, and every retained change ends at another such base. -/

open Selection

variable {δ d C σ l : ℝ} {u : Flux.Base} {D : Set ℝ}

theorem Choice.discard (g : Choice C σ u l D)
    {Z : Set ℝ} (hm : MeasurableSet Z) (hz : volume Z = 0) :
    Choice C σ u l (D \ Z) := by
  have a := g.law
  have hf : RightFull (D \ Z) := by
    apply a.full.congr
    intro r
    have he : volume (Ioo 0 r ∩ Dᶜ) = volume (Ioo 0 r ∩ (D \ Z)ᶜ) := by
      apply measure_congr
      filter_upwards [show ∀ᵐ t, t ∉ Z from by simpa [ae_iff] using hz] with t ht
      apply propext
      change t ∈ Ioo 0 r ∩ Dᶜ ↔ t ∈ Ioo 0 r ∩ (D \ Z)ᶜ
      simp [ht]
    rw [he]
  have e {ε} (hε : ε ∈ D \ Z) : phases u l (D \ Z) ε = phases u l D ε := by
    simp only [phases,step,if_pos hε,if_pos hε.1]
  have hs := nhdsWithin_mono (0:ℝ) (show D \ Z ⊆ D from sdiff_subset)
  refine ⟨g.base,fun ε hε => g.members _ hε.1,
    ⟨⟨⟨a.base,sdiff_subset.trans a.positive,hf,?_,?_⟩,?_⟩,
    a.measurable.diff hm,by simp [phases,step],a.original,?_,?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin,a.common.filter_mono hs] with t ht hh
    rwa [e ht]
  · intro j
    obtain ⟨η,hη,B,hB,hb⟩ := a.blocks j
    refine ⟨η,hη,B,hB,?_⟩
    filter_upwards [self_mem_nhdsWithin,hb.filter_mono hs] with t ht hh
    rwa [e ht]
  · obtain ⟨S,r,hx,hy⟩ := a.control
    exact ⟨S,r,hx,fun t ht => e ht ▸ hy t ht.1⟩
  · exact fun t ht => e ht ▸ a.perturbed t ht.1
  exact fun t ht => e ht ▸ a.reverse t ht.1

theorem common_section (h : Design δ d C σ u) {P : Pair → Prop} (hp : ∀ᵐ q ∂area, P q) :
    ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ selected C σ u ∧ volume S = volume (selected C σ u) ∧
      ∀ l ∈ S, ∃ D, Choice C σ u l D ∧
        ∀ ε ∈ D, l+ε ∈ S ∧ P (Selection.record u l,phases u l D ε) := by
  have ha := (ae_restrict_iff' (measurable_selected C σ u)).mp (choices_for h hp)
  obtain ⟨N,hn,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  refine ⟨selected C σ u \ N,(measurable_selected C σ u).diff hm,sdiff_subset,
    measure_sdiff_null hz,?_⟩
  intro x hx
  obtain ⟨D,g,hd⟩ := not_not.mp (mt (@hn x) hx.2) hx.1
  have hT := measurePreserving_add_left (volume : Measure ℝ) x
  refine ⟨_,g.discard (hT.measurable hm) (hT.quasiMeasurePreserving.preimage_null hz),?_⟩
  intro ε hε
  refine ⟨⟨g.members ε hε.1,hε.2⟩,?_⟩
  simpa only [phases,step,if_pos hε,if_pos hε.1] using hd ε hε.1

variable {w : ℕ → ℕ → ℝ}

/-- The expansion rates may be restricted to a measurable section of
full relative measure closed under every allowed positive step. -/
theorem tidal_section_for (hδ : 0 < δ)
    (hw : ∀ n i, w n i ∈ Icc (0:ℝ) 1) {P : Pair → Prop} (hp : ∀ᵐ q ∂area, P q) :
    ∃ d C, ∀ A, ∃ u σ, A ≤ u 0 ∧ Data.Arcs δ d ∧
      ∃ S : Set ℝ, MeasurableSet S ∧ (∃ K ⊆ S, IsCompact K ∧ 0 < volume K) ∧
        S ⊆ selected C σ u ∧ volume S = volume (selected C σ u) ∧
        ∀ l ∈ S, ∃ D, MeasurableSet D ∧ D ⊆ Ioi 0 ∧ RightFull D ∧
          (∀ ε ∈ D, l+ε ∈ S ∧ P (Selection.record u l,phases u l D ε)) ∧
          ∀ c, ∃ p : Family δ d C σ l c u D, p.Geometry ∧ p.Result w := by
  obtain ⟨d,C,h⟩ := design hδ
  obtain ⟨_,_,_,hs⟩ := h 0
  obtain ⟨B,hB⟩ := Finite.strict C hs.arcs.buffer
  refine ⟨d,C,fun A => ?_⟩
  obtain ⟨u,σ,hu,h'⟩ := h (max A B)
  obtain ⟨S,hm,hs,heq,hS⟩ := common_section h' ((schedules hw).and hp)
  have hpos := h'.family.positive.trans_le heq.ge
  refine ⟨u,σ,(le_max_left _ _).trans hu,h'.arcs,S,hm,hm.exists_lt_isCompact hpos,
    hs,heq,fun l hl => ?_⟩
  obtain ⟨D,g,hg⟩ := hS l hl
  refine ⟨D,g.law.measurable,g.law.positive,g.law.full,fun ε hε =>
    ⟨(hg ε hε).1,(hg ε hε).2.2⟩,fun c => ?_⟩
  obtain ⟨p⟩ := construct h' g (fun a ha ht =>
    hB a ha (((le_max_right _ _).trans hu).trans ht.le)) c
  exact ⟨p,p.geometry,p.result hw fun ε hε => (hg ε hε).2.1⟩

theorem tidal_section (hδ : 0 < δ)
    (hw : ∀ n i, w n i ∈ Icc (0:ℝ) 1) :
    ∃ d C, ∀ A, ∃ u σ, A ≤ u 0 ∧ Data.Arcs δ d ∧
      ∃ S : Set ℝ, MeasurableSet S ∧ (∃ K ⊆ S, IsCompact K ∧ 0 < volume K) ∧
        S ⊆ selected C σ u ∧ volume S = volume (selected C σ u) ∧
        ∀ l ∈ S, ∃ D, MeasurableSet D ∧ D ⊆ Ioi 0 ∧ RightFull D ∧
          (∀ ε ∈ D, l+ε ∈ S) ∧ ∀ c, ∃ p : Family δ d C σ l c u D, p.Geometry ∧ p.Result w := by
  simpa using tidal_section_for hδ hw (P := fun _ => True) (.of_forall fun _ => trivial)

end
end Tidal.Letter
