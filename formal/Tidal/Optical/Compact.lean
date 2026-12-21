import Tidal.Optical.Regular
import Tidal.Volterra.Jets

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

variable {o : Orbit} {t c m k : ℝ} {p : ℝ → Plane}

variable {l : ℝ}

namespace Travel
variable (h : Travel o l)
include h

theorem smooth_limit (g : FinalGauge o c) (n : ℕ)
    {K : Set (Space × (Fin n → Space))} (hk : IsCompact K)
    (hs : ∀ v ∈ K, mechanical g (land g v.1) ≠ 0) :
    TendstoUniformlyOn (fun t v => iteratedFDeriv ℝ n (fun y => phase o c y t) v.1 v.2)
      (fun v => iteratedFDeriv ℝ n (land g) v.1 v.2) atTop K ∧
    TendstoUniformlyOn (fun t v => iteratedFDeriv ℝ n (fun y => time o c y t) v.1 v.2)
      (fun v => iteratedFDeriv ℝ n (duration o c) v.1 v.2) atTop K := by
  have ht := (clock h.zero identity h.positive h.limit).limit
  constructor
  · apply jets ht hk
    intro v hv
    obtain ⟨S,_,hd,_,he⟩ := (h.through g (hs v hv)).1
    exact ⟨S,hd,he.mono fun _ hy => ⟨hy.1,hy.2.2.1⟩⟩
  apply jets ht hk
  intro v hv
  obtain ⟨_,D,_,hd,he⟩ := (h.through g (hs v hv)).1
  exact ⟨D,hd,he.mono fun _ hy => ⟨hy.2.1,hy.2.2.2⟩⟩

theorem homeo (g : FinalGauge o c) (hi : ∀ a, Function.Injective (endpoint o a)) :
    ∃ e : Space ≃ₜ Space, (e : Space → Space) = land g ∧ MeasurePreserving e volume volume ∧
      TendstoLocallyUniformly (fun t z => phase o c z t) e atTop ∧
      (∀ F : ℝ → Space → Space, (∀ t ≥ 0, ∀ y, phase o c (F t y) t = y) →
        TendstoLocallyUniformly F e.symm atTop) ∧
      ∀ z, mechanical g (e z) ≠ 0 →
        Exact form e (duration o c) z ∧ ContDiffAt ℝ ∞ e.symm (e z) := by
  obtain ⟨e,he⟩ := (h.shape g).homeo fun m => by
    obtain ⟨r,hr,_⟩ := (h.uniform (label (polar o c) m)).inverse (hi _)
    exact ⟨r,hr⟩
  refine ⟨e,he,he.symm ▸ h.volume_preserving g,?_,fun _ hr => h.backward g he hr,?_⟩
  · rw [he]
    exact h.forward g
  intro z hz
  have hh : Exact form e (duration o c) z := by
    rw [he] at hz ⊢
    exact (h.through g hz).2
  exact ⟨hh,hh.inverse full⟩

end Travel

end
end Tidal.Optical
