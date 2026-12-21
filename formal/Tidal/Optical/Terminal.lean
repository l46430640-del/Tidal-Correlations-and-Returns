import Tidal.Photon.Simple
import Tidal.Optical.Compact

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

variable {o : Orbit} {t c l : ℝ}

namespace Travel
variable (h : Travel o l)
include h

theorem land_injective (g : FinalGauge o c) : Function.Injective (land g) := by
  have hh : Photon.evolve h c 1 1 = land g := by
    ext z : 1
    simpa only [abs_one,Photon.scale_one] using Photon.positive_end h one_ne_zero g z
  rw [← hh]
  exact (Photon.bijective h c 1 1).1

theorem injective (a : Mark) : Function.Injective (endpoint o a) := by
  let c := a.c+2*o.h o.a
  obtain ⟨g⟩ := exists_gauge h.zero c
  have ht : Photon.Shape (land g) := by
    intro y
    rw [(h.shape g).shape y]
    exact ⟨rfl,rfl⟩
  let μ : Plane := ![a.m,a.k]
  have hm : label (polar o c) μ = a := by simp [label,polar,c,μ]
  intro p q he
  have hh : (land g ((μ,p),0)).1 = (land g ((μ,q),0)).1 := by
    change adjust (correction g) (μ,endpoint o (label (polar o c) μ) p) =
      adjust (correction g) (μ,endpoint o (label (polar o c) μ) q)
    rw [hm,he]
  have hi := ht.reduced (h.land_injective g) hh
  exact (Prod.mk.inj hi).2

theorem terminal : Terminal o :=
  ⟨h.zero,lapse_limit o,⟨l,h.limit⟩,h.arrives,h.injective⟩

theorem scattering (g : FinalGauge o c) :
    ∃ e : Space ≃ₜ Space, (e : Space → Space) = land g ∧ MeasurePreserving e volume volume ∧
      TendstoLocallyUniformly (fun t z => phase o c z t) e atTop ∧
      (∀ F : ℝ → Space → Space, (∀ t ≥ 0, ∀ y, phase o c (F t y) t = y) →
        TendstoLocallyUniformly F e.symm atTop) ∧
      ∀ z, mechanical g (e z) ≠ 0 →
        Exact form e (duration o c) z ∧ ContDiffAt ℝ ∞ e.symm (e z) :=
  h.homeo g h.injective

end Travel

theorem terminal_iff (o : Orbit) : Terminal o ↔ ∃ l, Travel o l := by
  constructor
  · intro h
    obtain ⟨l,hl⟩ := h.light
    exact ⟨l,h.zero,hl⟩
  rintro ⟨l,h⟩
  exact h.terminal

end
end Tidal.Optical
