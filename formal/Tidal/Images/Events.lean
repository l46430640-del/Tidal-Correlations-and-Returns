import Tidal.Images.Triples

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Images
noncomputable section
open scoped NNReal

open Real Shadow Polarity
open scoped Classical
variable {a : Train} {r g A : ℕ → ℝ} {f : ℝ → ℝ} {P : ℕ → Prop}
  {B : Set ℝ} {ε c u v w x y d m C : ℝ}

open Turn Tidal.Frame Tidal.Data Pulse Tides Residue Passage Panorama
open Zoom (Side)
variable {γ : ℝ → ℝ} {δ t : ℝ} {p : ℕ → ℕ}

open Transits
variable {R : ℕ → ℝ} {E : Set ℝ} {D : ℝ → ℝ}

def late (R : ℕ → ℝ) (E : Set ℝ) (D : ℝ → ℝ) (t₀ : ℝ) (i : ℕ) :=
  if R i ∈ E ∧ t₀ ≤ R i then D (R i) else 0

theorem late_read (s : Stream a R E D) (t₀ : ℝ) : Latitude.Accurate a (late R E D t₀) := by
  obtain ⟨c,hc,he⟩ := s.precise.accurate
  refine ⟨c,hc,?_⟩
  filter_upwards [he,s.counts,(s.lists univ).diverges.eventually (eventually_ge_atTop t₀)]
    with i hi hh ht
  rw [late,if_pos ⟨(hh.2 _ (s.inside i)).mpr rfl,ht⟩]
  exact hi

/-- Observations are attached to the unique sweep bearing each
event. The counting denominator is the size of the set of event
times. The measuring path can differ from the one marking events. -/
theorem event_law {J : ℕ → ℕ} (hc : Timing.Chain a x J C) (ha : Controlled a C)
    (hx : Generic.Standard x) (h : Path a.o γ δ) (s : Stream a R E D)
    (hu : 1 ≤ u) (hv : u < v) (hB : Bin u v B) {F : Triple → ℝ} (hF : Continuous F) :
    ∀ᶠ t₀ in atTop, Tendsto (fun t =>
      sum (fun i => R i ∈ samples E D B ∧ t₀ ≤ R i) (F ∘ triple a γ) (Timing.index R t) /
        ((samples E D B ∩ Ico t₀ t).ncard:ℝ)) atTop
      (𝓝 ((∫ y in u..v, F (curve y)/y)/(log v-log u))) := by
  have he := s.lists B
  have hs : Tendsto (Timing.index R) atTop atTop := by
    refine tendsto_atTop.mpr fun i => ?_
    filter_upwards [eventually_gt_atTop (R i)] with t ht
    exact ((Timing.index_iff he.monotone he.diverges).mpr ht).le
  filter_upwards [he.enumeration] with t₀ h₀
  have hz : (0:ℝ) ∉ B := fun hb => (zero_lt_one.trans_le hu).not_ge (hB.2 hb).1
  have hh : (fun i => late R E D t₀ i ∈ B) =
      (fun i => R i ∈ samples E D B ∧ t₀ ≤ R i) := by
    funext i
    simp only [late,samples,mem_inter_iff,mem_preimage]
    apply propext
    split <;> tauto
  apply ((law hc ha hx h (late_read s t₀) hu hv hB hF).comp hs).congr
  intro t
  simp only [Function.comp_apply,mean,h₀,hh]

end
end Tidal.Images
