import Tidal.Photon.Surjection

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

variable {u v : unitInterval} (h : Travel o l)

def movie (h : Travel o l) (c : ℝ) (u : unitInterval) (a : ℝ) (z : Space) : Film :=
  (realize h c u a z).choose

theorem member (c : ℝ) (u : unitInterval) (a : ℝ) (z : Space) :
    (a,movie h c u a z) ∈ tracks o c l := (realize h c u a z).choose_spec.1

@[simp] theorem at_epoch (c : ℝ) (u : unitInterval) (a : ℝ) (z : Space) :
    movie h c u a z u = z := (realize h c u a z).choose_spec.2

/-- A simple fiber gives joint continuity all the way to zero rest mass
and zero area, even if the inverse is multivalued elsewhere. -/
theorem single (c : ℝ) (hi : ∀ Y : Film, (a,Y) ∈ tracks o c l → Y u = z →
    Y = movie h c u a z) :
    ContinuousAt (fun p : Reading => movie h c p.1 p.2.1 p.2.2) (u,a,z) := by
  intro S hs
  change S ∈ 𝓝 (movie h c u a z) at hs
  change ∀ᶠ p : Reading in 𝓝 (u,a,z), movie h c p.1 p.2.1 p.2.2 ∈ S
  have hh : ∀ᶠ p in 𝓝 (u,a,z), ∀ q ∈ observe o c l ⁻¹' {p}, q.2.val.2 ∈ S := by
    apply (proper h c).isClosedMap.eventually_nhds_fiber
    rintro ⟨v,⟨⟨b,X⟩,hx⟩⟩ he
    change (v,b,X v) = (u,a,z) at he
    obtain ⟨rfl,rfl,he'⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
    have hc : Continuous (fun q : Scene o c l => q.2.val.2) := by fun_prop
    rw [← hi X hx he'] at hs
    exact hc.continuousAt hs
  filter_upwards [hh] with ⟨v,b,y⟩ hy
  exact hy (v,⟨(b,movie h c v b y),member h c v b y⟩)
    (show (v,b,movie h c v b y v) = (v,b,y) by rw [at_epoch])

def propagate (h : Travel o l) (c : ℝ) (a : ℝ) (z : Space) := movie h c 0 a z
def send (h : Travel o l) (c : ℝ) (u : unitInterval) (a : ℝ) (z : Space) :=
  propagate h c a z u

theorem propagates (c a : ℝ) (z : Space) :
    (a,propagate h c a z) ∈ tracks o c l := member h c 0 a z

@[simp] theorem initial (c a : ℝ) (z : Space) : propagate h c a z 0 = z :=
  at_epoch h c 0 a z

theorem determined (c : ℝ) {X : Film} (hx : (a,X) ∈ tracks o c l)
    (hz : z ∈ alive a) (he : X 0 = z) : X = propagate h c a z :=
  unique h hx (propagates h c a z) (he.symm ▸ hz) (he.trans (initial h c a z).symm)

theorem joint (c : ℝ) (hz : z ∈ alive a) :
    ContinuousAt (fun p : ℝ × Space => propagate h c p.1 p.2) (a,z) :=
  (single h c (fun _ hx he => determined h c hx hz he)).comp (x := (a,z))
    (f := fun p => ((0:unitInterval),p)) (by fun_prop)

theorem received (c : ℝ) (u : unitInterval) (hz : z ∈ alive a) :
    send h c u a z ∈ alive a :=
  invariant h (propagates h c a z) 0 u (by rwa [initial])

theorem onto (c : ℝ) (u : unitInterval) (a : ℝ) :
    SurjOn (send h c u a) (alive a) (alive a) := by
  intro y hy
  let X := movie h c u a y
  have hz := invariant h (member h c u a y) u 0 (by rwa [at_epoch])
  refine ⟨X 0,hz,?_⟩
  rw [send,← determined h c (member h c u a y) hz rfl,at_epoch]

end
end Tidal.Photon
