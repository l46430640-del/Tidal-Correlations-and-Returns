import Tidal.Gauge.Power

open Set Filter Topology Real
namespace Tidal.Gauge
noncomputable section
open Tidal.Frame Axis Particle Tides Spectral Boost
open scoped Matrix Classical

theorem denominator (g : Weaver.Metric) (p : Weaver.Point) {e : Axis → Four} (h : Ortho e)
    {v : Velocity} (hv : v.unit) :
    Matrix.trace (measured g p e ^ 2) ≠ 0 ↔ Matrix.trace (Vacuum.reading g p v ^ 2) ≠ 0 := by
  change _ ↔ Matrix.trace (measured g p (boost v) ^ 2) ≠ 0
  have ho : Ortho (boost v) := orthonormal hv
  rw [trace_power g p h,trace_power g p ho,map_ne_zero_iff _ (parity e).injective,
    map_ne_zero_iff _ (parity (boost v)).injective]

theorem scale {U M : Mat} {k : ℝ} (hu : moduli U = moduli M) (hs : IsScale M k) :
    IsScale U k := by
  obtain ⟨z,hz,he⟩ := hs.attains
  refine ⟨hs.nonnegative,?_,fun w hw => ?_⟩
  · change k^2 ∈ moduli U
    rw [hu]
    exact ⟨z,hz,he⟩
  have hw' : ‖w‖ ∈ moduli M := hu ▸ (show ‖w‖ ∈ moduli U from ⟨w,hw,rfl⟩)
  obtain ⟨t,ht,hh⟩ := hw'
  exact hh ▸ hs.largest t ht

theorem crossing {e : Axis → Four} (h : Ortho e) (z : ℂ) :
    (parity e z).im = 0 ↔ z.im = 0 := by
  rw [(coordinates h _).2]
  rcases dichotomy h with he | he <;> simp [he]

theorem transverse {S T : ℝ → ℂ} {t σ d : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : ∀ᶠ u in 𝓝 t, (T u).im = σ*(S u).im)
    (hd : d ≠ 0) (ht : HasDerivAt (fun u => (S u).im) d t) :
    ∃ d' ≠ 0, HasDerivAt (fun u => (T u).im) d' t := by
  have hn : σ ≠ 0 := by rcases hσ with rfl|rfl <;> norm_num
  exact ⟨_,mul_ne_zero hn hd,(ht.const_mul σ).congr_of_eventuallyEq h⟩

theorem orientation_near {e : ℝ → Axis → Four} {t : ℝ}
    (ho : ∀ᶠ u in 𝓝 t, Ortho (e u)) (hc : ContinuousAt e t) :
    ∀ᶠ u in 𝓝 t, orientation (e u) = orientation (e t) := by
  have h : ContinuousAt (fun u => orientation (e u)) t := by
    have he (i j : Axis) : ContinuousAt (fun u => e u i j) t :=
      (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hc)
    simp [orientation,pair,Fin.sum_univ_succ,wedge]
    fun_prop
  rcases dichotomy ho.self_of_nhds with ht | ht
  · have hp : ∀ᶠ u in 𝓝 t, 0 < orientation (e u) :=
      h.eventually (lt_mem_nhds (by rw [ht]; norm_num : 0 < orientation (e t)))
    filter_upwards [ho,hp] with u hu hp'
    rcases dichotomy hu with h' | h' <;> linarith
  have hn : ∀ᶠ u in 𝓝 t, orientation (e u) < 0 :=
    h.eventually (gt_mem_nhds (by rw [ht]; norm_num : orientation (e t) < 0))
  filter_upwards [ho,hn] with u hu hn'
  rcases dichotomy hu with h' | h' <;> linarith

end
end Tidal.Gauge
