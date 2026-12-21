import Tidal.Photon.Regular
import Tidal.Volterra.Jets

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

/-- Keep the mass as a constant coordinate to obtain joint smoothness,
including across the massless slice. -/
abbrev StateSpace := ℝ × Space
abbrev Input := Background × StateSpace

def parameters (p : Input) : Point := (weight p.2.1 p.1,p.2.2)
def safe : Set Input := parameters ⁻¹' regular
def lift (p : Input) : StateSpace := (0,field (parameters p))

theorem smooth_parameters : ContDiff ℝ ∞ parameters := by
  apply ContDiff.prodMk _ (by fun_prop)
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ ∞ (fun p : Input => weight p.2.1 p.1 i)
  unfold weight; split <;> fun_prop

theorem open_safe : IsOpen safe := regular_open.preimage smooth_parameters.continuous

theorem smooth_lift : ContDiffOn ℝ ∞ lift safe :=
  contDiffOn_const.prodMk (field_smooth.comp smooth_parameters.contDiffOn (mapsTo_preimage ..))

def together (h : Travel o l) (c : ℝ) (p : StateSpace) : Trajectory StateSpace :=
  ⟨fun u => (p.1,propagate h c p.1 p.2 u),by fun_prop⟩

variable (h : Travel o l) {p : StateSpace}

theorem lifted (c : ℝ) (hp : p.2 ∈ alive p.1) :
    Runs (fun t => profile o c t l) (tick o l) safe lift p
      (Volterra.extend (together h c p) ∘ dial o l) := by
  let X := propagate h c p.1 p.2
  have hv := propagates h c p.1 p.2
  have hz : X 0 ∈ alive p.1 := by rwa [show X 0 = p.2 from initial ..]
  have hr := runs h hv hz
  refine ⟨Prod.ext rfl (hr.start.trans (initial h ..)),
    continuousOn_const.prodMk hr.continuous,hr.inside,?_⟩
  intro t ht
  have hd := (hasDerivWithinAt_const t (Ici t) p.1).prodMk (hr.rate t ht)
  exact hd.congr_deriv (Prod.ext (smul_zero _).symm rfl)

theorem whole (g : FinalGauge o c) (hp : p.2 ∈ alive p.1)
    (hr : mechanical g (propagate h c p.1 p.2 1) ≠ 0) :
    ContDiffAt ℝ ∞ (together h c) p := by
  have hc := dial_clock h
  have ha : ContinuousOn (fun t => profile o c t l) (Ici 0) :=
    fun _ ht => (continuous_profile (h.zero.le.trans ht) c continuousAt_const).continuousWithinAt
  obtain ⟨d,hd,he⟩ := hc.compactify ha (profile_limit g l)
  have hk : EqOn (Volterra.extend d ∘ dial o l) (fun t => profile o c t l) (Ici 0) :=
    fun t ht => he t ht
  have hf : (d 1,together h c p 1) ∈ safe := by
    change (weight p.1 (d 1),propagate h c p.1 p.2 1) ∈ regular
    rwa [hd,weighted_last,regular_iff]
  obtain ⟨Y,hy,_⟩ := (lifted h c hp).finish hc smooth_lift.continuousOn hk
    (hc.tendsto (together h c p)) hf
  obtain ⟨S,_,hs⟩ := family open_safe smooth_lift hy
  apply hs.smooth.congr_of_eventuallyEq
  filter_upwards [hs.nearby,open_domain.mem_nhds hp] with q hq hz
  exact hc.dense fun t ht => (lifted h c hz).unique
    (hq.run hc smooth_lift.continuousOn hk) ha hc.continuous open_safe smooth_lift ht

end
end Tidal.Photon
