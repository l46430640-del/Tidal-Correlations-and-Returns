import Tidal.Echo.Tails

open Set Filter Topology Real
namespace Tidal.Echo
noncomputable section
open BianchiIX MeasureTheory Entropy
open scoped Classical ENNReal

variable {A E : Set ℝ} {f : ℝ → ℝ} {K : ℝ}

def Thick (E : Set ℝ) := ∀ x ∈ E, ∀ a b : ℚ, x ∈ Ioo (a:ℝ) b →
    0 < volume (Ioo (a:ℝ) b ∩ E)

theorem image_positive (h : Fiber E f K) (hf : Measurable f)
    (hA : MeasurableSet A) (hs : A ⊆ E) (ha : 0 < volume A) :
    MeasurableSet (f '' A) ∧ 0 < phase (f '' A) := by
  have hi : InjOn f A := by
    intro x hx y hy he
    have hh := h.lower x (hs hx) y (hs hy)
    simpa [he,sub_eq_zero] using hh
  refine ⟨hA.image_of_measurable_injOn hf hi,pos_of_ne_zero fun h0 => ha.ne' ?_⟩
  have ht : ∀ᵐ z ∂phase, z ∉ f '' A := by simpa only [ae_iff,not_not,ofPred_mem_eq] using h0
  have hu := ae_iff.mp (show ∀ᵐ x ∂volume.restrict E, x ∉ A from
    (h.pull ht).mono fun x hx he => hx ⟨x,he,rfl⟩)
  simpa only [not_not,ofPred_mem_eq,Measure.restrict_apply hA,inter_eq_left.mpr hs] using hu

theorem hit (h : Fiber E f K) (hf : Measurable f) (hA : MeasurableSet A) (hs : A ⊆ E)
    (ha : 0 < volume A) (k : ℕ) :
    ∀ᵐ x ∂volume.restrict E, ∃ y ∈ A, Joins (gaussMap^[k] (f x)) (f y) := by
  obtain ⟨hm,hp⟩ := image_positive h hf hA hs ha
  have hh := (measurePreserving_gaussMap.iterate k).quasiMeasurePreserving.ae
    (gaussMeasure_absolutelyContinuous.ae_le (visits hm hp))
  filter_upwards [h.pull (volume_restrict_absolutelyContinuous_gaussMeasure.ae_le hh)] with x hx
  obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := hx
  exact ⟨y,hy,he⟩

theorem dense (h : Fiber E f K) (hf : Measurable f) (ht : Thick E) :
    ∀ᵐ x ∂volume.restrict E, ∀ k : ℕ, Dense {y : E | Joins (gaussMap^[k] (f x)) (f y)} := by
  have hh : ∀ᵐ x ∂volume.restrict E, ∀ (a b : ℚ), 0 < volume (Ioo (a:ℝ) b ∩ E) →
      ∀ k : ℕ, ∃ y ∈ Ioo (a:ℝ) b ∩ E, Joins (gaussMap^[k] (f x)) (f y) := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ae_all_iff.mpr fun hp =>
      ae_all_iff.mpr (hit h hf (measurableSet_Ioo.inter h.domain) inter_subset_right hp)
  filter_upwards [hh] with x hx k
  refine Metric.dense_iff.mpr fun z r hr => ?_
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (sub_lt_self (z:ℝ) hr)
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (lt_add_of_pos_right (z:ℝ) hr)
  obtain ⟨y,⟨⟨hl,hu⟩,hy⟩,he⟩ := hx a b (ht _ z.2 a b ⟨ha',hb⟩) k
  refine ⟨⟨y,hy⟩,Metric.mem_ball.mpr ?_,he⟩
  change dist y (z:ℝ) < r
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end
end Tidal.Echo
