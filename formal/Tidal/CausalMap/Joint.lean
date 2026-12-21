import Tidal.CausalMap.Maps

open Set Filter Topology Metric MeasureTheory
namespace Tidal.CausalMap
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica
open Pilot (Plane jump Deck)
open Liouville Transport
open Scattering (Space FinalGauge exists_gauge)
open Volterra (Exact Through Trajectory)
open Optical (Travel)
open Photon (alive)
open scoped Classical ContDiff
variable {s : Model} {r : Reference} {a b l t T : ℝ} {u : unitInterval}
  {g : FinalGauge r.o r.offset} {μ q : Plane} {z w : Space}

variable {F : unitInterval → ℝ → Space → Space} (s r)

theorem joint (hc : ContinuousAt (Photon.varies F) (u,a,encode s r z)) :
    ContinuousAt (Photon.varies (fun u a => conjugate s r (F u a))) (u,a,z) := by
  have he : Continuous (fun p : Photon.Reading => (p.1,p.2.1,encode s r p.2.2)) :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk
      ((smooth_encode s r).continuous.comp continuous_snd.snd))
  exact (smooth_decode s r).continuous.continuousAt.comp (x := (u,a,z))
    (hc.comp (x := (u,a,z)) (f := fun p : Photon.Reading =>
      (p.1,p.2.1,encode s r p.2.2)) he.continuousAt)

variable (hw : Travel r.o l) (u : unitInterval)

theorem continuous (hz : z ∈ alive a) :
    ContinuousAt (Photon.varies (forward s r hw)) (u,a,z) :=
  joint s r (Photon.forward_continuous hw r.offset u ((encode_live s r a z).mpr hz))

theorem continuous_inverse (hz : z ∈ alive a) :
    ContinuousAt (Photon.varies (reverse s r hw)) (u,a,z) :=
  joint s r (Photon.back_continuous hw r.offset u ((encode_live s r a z).mpr hz))

theorem uniform {K : Set Space} (hk : IsCompact K) (hd : K ⊆ alive a) :
    TendstoUniformlyOn (fun p : unitInterval × ℝ => forward s r hw p.1 p.2)
      (forward s r hw u a) (𝓝 (u,a)) K ∧
    TendstoUniformlyOn (fun p : unitInterval × ℝ => reverse s r hw p.1 p.2)
      (reverse s r hw u a) (𝓝 (u,a)) K :=
  ⟨Photon.compact hk (fun _ hz => continuous s r hw u (hd hz)),
    Photon.compact hk (fun _ hz => continuous_inverse s r hw u (hd hz))⟩

theorem continuous_fixed (hz : z ∈ alive a) :
    ContinuousAt (forward s r hw u a) z :=
  (continuous s r hw u hz).comp (x := z) (f := fun y => (u,a,y)) (by fun_prop)

theorem vary_mass (hz : z ∈ alive a) :
    Tendsto (fun b => forward s r hw u b z) (𝓝[≠] a) (𝓝 (forward s r hw u a z)) :=
  ((continuous s r hw u hz).comp (x := a) (f := fun b => (u,b,z)) (by fun_prop)).continuousWithinAt

end
end Tidal.CausalMap
