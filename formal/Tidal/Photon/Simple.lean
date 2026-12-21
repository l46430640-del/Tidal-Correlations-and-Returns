import Tidal.Bend.Recover
import Tidal.Photon.Stationary
import Tidal.Photon.Uniform

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

variable {u : unitInterval} (h : Travel o l)

include h in
theorem simple (c : ℝ) (u : unitInterval) (hz : z ∈ alive a) : Simple o c l u a z := by
  by_cases hu : u = 1
  case neg => exact finite_simple h c hu hz
  subst u
  obtain ⟨g⟩ := exists_gauge h.zero c
  by_cases hr : mechanical g z = 0
  case neg => exact regular_simple h g hr a
  intro X Y hx hy ex ey
  have he := ex.trans ey.symm
  have hv : X 1 ∈ alive a := ex.symm ▸ hz
  have hw : Y 1 ∈ alive a := ey.symm ▸ hz
  rw [← ex] at hr
  by_cases hμ : (X 1).1.1 = 0
  case neg => exact Bend.recover h hx hy he hμ hr
  have ha : a ≠ 0 := by
    rcases hv with ha | h' | h'
    · exact ha
    · exact (h' hμ).elim
    exact (h' (by simpa [mechanical,hμ] using hr)).elim
  have h₀ := invariant h hx 1 0 hv
  apply unique h hx hy h₀
  apply axial_injection h (g := g) ha
  · rw [reading_eq h hx h₀,reading_eq h hy (invariant h hy 1 0 hw),he]
  · rwa [reading_eq h hx h₀]
  rwa [reading_eq h hx h₀]

theorem two_sided (c : ℝ) (u : unitInterval) (a : ℝ) :
    Function.LeftInverse (inverse h c u a) (evolve h c u a) :=
  invert h (fun _ hz => simple h c u hz)

theorem bijective (c : ℝ) (u : unitInterval) (a : ℝ) : Function.Bijective (evolve h c u a) :=
  ⟨(two_sided h c u a).injective,fun z => ⟨_,right h c u a z⟩⟩

theorem back_continuous (c : ℝ) (u : unitInterval) (hz : z ∈ alive a) :
    ContinuousAt (varies (inverse h c)) (u,a,z) :=
  inverse_continuous h hz (simple h c u hz)

theorem back_uniform (c : ℝ) (u : unitInterval) {K : Set Space} (hk : IsCompact K)
    (hd : K ⊆ alive a) :
    TendstoUniformlyOn (fun p : unitInterval × ℝ => inverse h c p.1 p.2)
      (inverse h c u a) (𝓝 (u,a)) K :=
  inverse_uniform h hk hd (fun _ hz => simple h c u (hd hz))

end
end Tidal.Photon
