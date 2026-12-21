import Tidal.FreeFall.Targets

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Arrivals
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot FreeFall
open scoped ContDiff ENat ENNReal Classical
variable {s r : Model} {μ q : Plane} {p : Point} {h : Form} {B t x E d a b c D κ θ P C : ℝ}
  {γ : ℝ → Plane} {α : ℝ → ℝ} {G W : World} {o : Turn.Orbit}
  {S J : Set ℝ} {m : Charge} {f : ℝ → ℝ}

theorem travels (hg : Solution P G) (ht : Mosaic.Tail G s.g (track s μ q)) :
    ∀ᶠ t in atTop, Pilot.Flight (Pilot.metric G (Reduced.charge s.K μ)) (FreeFall.phase s μ q) t := by
  filter_upwards [eventually_ge_atTop s.A,ht] with t ha he
  unfold Pilot.Flight
  rw [Reduced.drive_eq hg s.solution (show 0 < (Reduced.charge s.K μ).twist from s.positive)
    (q := FreeFall.phase s μ q t) he]
  exact drive _ _ _ ha

theorem destination (hg : Reduced.Radial o κ c θ P G) (hs : Generic.Survey o C)
    (hm : 0 < m.twist) (hf : ∀ᶠ t in atTop, Pilot.Flight (Pilot.metric G m) γ t) :
    ∃ y, Tendsto (fun t => γ t 0) atTop (𝓝 y) := by
  obtain ⟨R,hR⟩ := hg.travel (Exposure.regular hs)
  obtain ⟨A,hA⟩ := eventually_atTop.mp
    (hf.and (eventually_ge_atTop (Landing.clock o κ o.a)))
  have hv := Pilot.valid hg.toSolution hm
  obtain ⟨L,hL,_⟩ := Horizon.destination (A := A) (f := fun t => γ t 0) hR
    (fun _ ht => (hA _ ht).1.dposition.continuousAt)
    (fun t ht _ => ⟨_,(hA _ ht).1.dposition,
      (Pilot.Form.travel (hv.positive _) (hv.causal _) _).le.trans_eq
        (hg.speed_eq (hA _ ht).2 _)⟩)
  exact ⟨L,hL⟩

theorem momentum (hg : Reduced.Radial o κ c θ P G) (hm : 0 < m.twist)
    (hf : ∀ᶠ t in atTop, Pilot.Flight (Pilot.metric G m) γ t) :
    ∃ B, ∀ᶠ t in atTop, |γ t 1| ≤ B := by
  let M := max (Impulse.cap o κ c) (max m.twist⁻¹ (max |m.first| |m.second|))
  have hl : Impulse.Limit o κ c M := Impulse.limit (le_max_left ..)
  have hu : Impulse.Fixed m M :=
    ⟨hm,le_max_of_le_right (le_max_left ..),
      le_max_of_le_right (le_max_of_le_right (le_max_left ..)),
      le_max_of_le_right (le_max_of_le_right (le_max_right ..))⟩
  obtain ⟨A,hA⟩ := eventually_atTop.mp hf
  obtain ⟨a,ha,ht⟩ := ((eventually_ge_atTop o.a).and
    ((Reduced.top o κ).eventually (eventually_ge_atTop A))).exists
  refine ⟨Impulse.box M |γ (Landing.clock o κ a) 1|,?_⟩
  filter_upwards [eventually_ge_atTop (Landing.clock o κ a)] with t he
  obtain ⟨b,hb,rfl⟩ := Reduced.time_after ha he
  exact Impulse.substrip hl hu hg.toSolution hb
    (fun _ hv => hA _ (ht.trans (Reduced.time_mono ha hv.1 κ)))
    (fun _ hv => ⟨_,Voyage.radial_slip hg (ha.trans hv.1) _⟩) le_rfl

end
end Tidal.Arrivals
