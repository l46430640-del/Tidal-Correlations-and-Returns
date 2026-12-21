import Tidal.Optical.Strip
import Tidal.Optical.Finite

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

variable {o : Orbit} {t c m k : ℝ} {p : ℝ → Plane}

variable {l : ℝ}

theorem compact_strip {K : Set Scattering.Space} (hK : IsCompact K) :
    ∃ B, K ⊆ strip B := by
  have hc : Continuous (fun z : Scattering.Space => z.1.1 0) := by fun_prop
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨B,fun z hz => hB z hz⟩

theorem finite_continuous (h0 : o.a = 0) (ht : 0 ≤ t) (c : ℝ) :
    Continuous (fun y => phase o c y t) :=
  continuous_iff_continuousAt.mpr fun z => (finite h0 ht c z).smooth.continuousAt

namespace Travel
variable (h : Travel o l)
include h

theorem forward (g : FinalGauge o c) :
    TendstoLocallyUniformly (fun t z => phase o c z t) (land g) atTop := by
  refine tendstoLocallyUniformly_iff_forall_isCompact.mpr fun K hK => ?_
  obtain ⟨B,hB⟩ := compact_strip hK
  exact (h.uniform_strip g B).mono hB

theorem continuous (g : FinalGauge o c) : Continuous (land g) :=
  (h.forward g).continuous ((eventually_ge_atTop 0).mono
    (fun _ ht => finite_continuous h.zero ht c)).frequently

/-- Only the first conserved momentum needs to be bounded. Thus the
uniform estimate also applies to preimages under the finite maps. -/
theorem inverse_on (g : FinalGauge o c) {Ω : Set Space} (ho : IsOpen Ω) {i : Space → Space}
    (hi : ContinuousOn i Ω) (he : ∀ z, land g z ∈ Ω → i (land g z) = z)
    {F : ℝ → Space → Space} (hr : ∀ t ≥ 0, ∀ z, phase o c (F t z) t = z)
    {K : Set Space} (hK : IsCompact K) (hs : K ⊆ Ω) :
    TendstoUniformlyOn F i atTop K := by
  obtain ⟨B,hB⟩ := compact_strip hK
  obtain ⟨r,hr',hw⟩ := hK.exists_cthickening_subset_open ho hs
  have hu := hK.cthickening.uniformContinuousOn_of_continuous (hi.mono hw)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he' => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu ε he'
  filter_upwards [eventually_ge_atTop (0:ℝ),Metric.tendstoUniformlyOn_iff.mp
    (h.uniform_strip g B) _ (lt_min hδ hr')] with t ht hh z hz
  have hf := hr t ht z
  have hm : phase o c (F t z) t ∈ strip B := hf.symm ▸ hB hz
  have hv := hh (F t z) hm
  rw [hf] at hv
  have hl := mem_cthickening_of_dist_le _ _ r K hz (lt_min_iff.mp hv).2.le
  have ha := hd z (self_subset_cthickening _ hz) _ hl
    (by rw [dist_comm]; exact (lt_min_iff.mp hv).1)
  rwa [he _ (hw hl)] at ha

theorem backward (g : FinalGauge o c) {e : Space ≃ₜ Space}
    (he : (e : Space → Space) = land g) {F : ℝ → Space → Space}
    (hr : ∀ t ≥ 0, ∀ z, phase o c (F t z) t = z) :
    TendstoLocallyUniformly F e.symm atTop :=
  tendstoLocallyUniformly_iff_forall_isCompact.mpr fun K hK =>
    h.inverse_on g isOpen_univ e.symm.continuous.continuousOn
      (fun z _ => by rw [← he,e.symm_apply_apply]) hr hK (subset_univ K)

end Travel

end
end Tidal.Optical
