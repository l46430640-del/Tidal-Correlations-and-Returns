import Tidal.Photon.Action
import Tidal.Photon.Reconstruction
import Tidal.Optical.Regular

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

variable {u : unitInterval} (h : Travel o l)

theorem finite_exact (c : ℝ) (hu : u ≠ 1) (hz : z ∈ alive 0) :
    Exact form (evolve h c u 0) (fun _ => 0) z := by
  rcases readings h 0 u with e | ⟨t,ht,hv,_⟩
  · exact (hu e).elim
  rcases ht.eq_or_lt with e|ht
  · subst t
    rw [(dial_clock h).start] at hv
    have hh : u = 0 := Subtype.ext hv.symm
    have he : evolve h c u 0 = id := by
      ext y : 1
      simp [hh,evolve,send]
    rw [he]
    have hid : HasFDerivAt id (ContinuousLinearMap.id ℝ Space) z := hasFDerivAt_id z
    refine ⟨contDiffAt_id,contDiffAt_const,?_,?_⟩
    · intro v
      rw [(hasFDerivAt_const _ _).fderiv,hid.fderiv]
      simp
    intro v w
    rw [hid.fderiv]
    rfl
  obtain ⟨L,hL⟩ := early_segment h c 0 ht hv
  exact L.exact h hz (hL _ ((live_iff h c u 0 z).mpr hz))

theorem terminal_exact (g : FinalGauge o c) (hz : mechanical g (evolve h c 1 0 z) ≠ 0) :
    Exact form (evolve h c 1 0) (fun _ => 0) z := by
  obtain ⟨L,hL⟩ := full_segment h g 0
  exact L.exact h ((live_iff h c 1 0 z).mp (live_of_free g hz 0))
    (by rw [hL,regular_iff]; exact hz)

theorem smooth_inverse (hz : z ∈ alive 0)
    (hr : ∀ᶠ y in 𝓝 z, Simple o c l u 0 y)
    (hf : Exact form (evolve h c u 0) (fun _ => 0) (inverse h c u 0 z)) :
    ContDiffAt ℝ ∞ (inverse h c u 0) z := by
  obtain ⟨r,_,hd,hi⟩ := invert hf.smooth (hf.regular full)
  rw [right] at hd hi
  apply hd.congr_of_eventuallyEq
  filter_upwards [hi,hr,(open_alive 0).mem_nhds hz] with y hy hs hw
  have hv : r y ∈ alive 0 := (live_iff h c u 0 (r y)).mp (hy.symm ▸ hw)
  exact (congrArg (inverse h c u 0) hy.symm).trans (left h hv (by rwa [hy]))

theorem finite_inverse (c : ℝ) (hu : u ≠ 1) (hz : z ∈ alive 0) :
    ContDiffAt ℝ ∞ (inverse h c u 0) z :=
  smooth_inverse h hz (eventually_of_mem ((open_alive 0).mem_nhds hz)
    (fun _ hy => finite_simple h c hu hy)) (finite_exact h c hu (back_live h c u hz))

theorem terminal_inverse (g : FinalGauge o c) (hz : mechanical g z ≠ 0) :
    ContDiffAt ℝ ∞ (inverse h c 1 0) z :=
  smooth_inverse h (live_of_free g hz 0) (eventually_of_mem ((open_free g).mem_nhds
    (show z ∈ free g from hz)) (fun _ hy => regular_simple h g hy 0))
    (terminal_exact h g (by rw [right]; exact hz))

end
end Tidal.Photon
