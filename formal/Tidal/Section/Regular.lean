import Tidal.Section.Fold
import Tidal.Section.Volume
import Tidal.Generic.Recurrent

open Set Filter Topology Real
namespace Tidal.Section
noncomputable section
open Turn State Flux MeasureTheory Shadow
open scoped Classical

/-! All constants are uniform in momentum and twist on the section.
No interval in a fiber and no regularity of its boundary are needed. -/

open Selection (z)
open scoped ENNReal

structure Regular (c C ν : ℝ) (u : Base) : Prop where
  measurable : MeasurableSet (E c C u)
  phase : ∀ l ∈ E c C u, z u l ∈ Ioo (0:ℝ) 1 ∧ Irrational (z u l)
  error : ∀ l ∈ E c C u, ∀ a, Selection.Launch a (Selection.datum u l) →
    ∀ i, |Shadow.phase a.r i-a.r i| ≤ exp (-(ν*a.T i))
  lip : ∀ l ∈ E c C u, ∀ m ∈ E c C u,
    |(z u m-r u m)-(z u l-r u l)| ≤ exp (-(ν*u 0))*|m-l|
  upper : ∀ l ∈ E c C u, ∀ m ∈ E c C u,
    |z u m-z u l| ≤ (1+exp (-(ν*u 0)))*|m-l|
  isometry : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ l ∈ sheet c C σ u, ∀ m ∈ sheet c C σ u,
    |log (z u m)-log (z u l)+σ*(m-l)| ≤ 3*exp (-Xi (u 0))*|m-l|
  position : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ l ∈ sheet c C σ u,
    |log (z u l)+σ*log (2*exp l/|u 1|)| ≤ 2*weight c C (u 0)*exp (-Xi (u 0))
  density : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
    Fiber (sheet c C σ u) (z u) (2*weight c C (u 0))
  volume : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ S ⊆ sheet c C σ u,
    let ε := 3*exp (-Xi (u 0))
    ENNReal.ofReal (1-ε)*volume S ≤ volume ((log ∘ z u) '' S) ∧
    volume ((log ∘ z u) '' S) ≤ ENNReal.ofReal (1+ε)*volume S

theorem transverse {c C ν : ℝ} (hc : 0 < c) (hC : 0 < C) (hl : 1 ≤ ν) (hu : ν < 2) :
    ∀ᶠ A in atTop, ∀ u : Base, A ≤ u 0 → Regular c C ν u := by
  obtain ⟨α,hv,ha⟩ := exists_between hu
  obtain ⟨B,hB⟩ := eventually_atTop.1
    ((late c C hl hv ha).and (Selection.log_dominated 3 1))
  filter_upwards [eventually_ge_atTop B] with A hA u ht
  obtain ⟨h,hlog⟩ := hB (u 0) (hA.trans ht)
  rw [one_mul] at hlog
  refine ⟨(Selection.measurable_datum.comp (measurable_const.prodMk measurable_id))
    (measurable_region c C),fun _ he => ⟨(h.law hc he).1,(h.law hc he).2.1⟩,?_,
    fun _ he _ hf => h.lip hc he hf,fun _ he _ hf => h.upper_bound hc he hf,
    fun _ hs _ he _ hf => h.isometry hc hC hs he hf,
    fun _ hs _ he => h.folded hc hC hlog hs he,fun _ hs => h.fiber hc hC hs,
    fun _ hs _ he => h.distortion hc hC hs he⟩
  intro l he a hla i
  have hr := (h.run hc he hla).1
  exact (hr.shadow i).trans (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right hv.le (by linarith [(hr.sizes i).1]))))

theorem typical (T : ℝ) : ∀ᵐ v ∂volume, 0 < v 2 → ∃ C : ℕ, 1 ≤ (C:ℝ) ∧
    ∀ᶠ t in atTop, flow t (Generic.initial T v) ∈ region (1/512) (8*C) := by
  filter_upwards [Generic.active T,
    Generic.change_density (T := T) (P := fun x => Active x → ∃ C : ℕ, 1 ≤ (C:ℝ) ∧
      ∀ᶠ t in atTop, Safe C (flow t x)) (area_tail T)] with v ha hv hn
  obtain ⟨C,hC,h⟩ := hv hn ha
  exact ⟨C,hC,(Selection.of_tail ha hC h).mono fun _ ht => include_domain _ ht⟩

end
end Tidal.Section
