import Tidal.Voyage.Reference

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Voyage
noncomputable section
open scoped NNReal

open Real Pilot Quadrature Reduced Landing Horizon
open scoped ContDiff ENat
variable {o : Turn.Orbit} {m : Charge} {g G : World} {κ c θ P A B x y s t u E M : ℝ}
  {γ : ℝ → Plane} {R : ℝ → ℝ} {p : Plane}

def position (γ : ℝ → Plane) := limUnder atTop (fun t => γ t 0)
def terminal (o : Turn.Orbit) (κ : ℝ) (γ : ℝ → Plane) : Plane :=
  pair (position γ) (limUnder atTop (Impulse.payload o κ γ))

theorem destination (h : Radial o κ c θ P g) (hm : 0 < m.twist)
    (hr : Remaining R (rays g)) (hf : Travels g m (clock o κ o.a) γ) :
    Tendsto (fun t => γ t 0) atTop (𝓝 (position γ)) ∧
    ∀ t ≥ clock o κ o.a, |γ t 0-position γ| ≤ R t := by
  have hv := Pilot.valid h.toSolution hm
  obtain ⟨L,hL,he⟩ := Horizon.destination (A := clock o κ o.a) (f := fun u => γ u 0) hr
    (fun _ ht => (hf _ ht).dposition.continuousAt) fun t ht _ =>
    ⟨_,(hf _ ht).dposition,((Form.travel (hv.positive _) (hv.causal _) _).le.trans
      (h.speed_eq ht _).le)⟩
  rw [position,hL.limUnder_eq]
  exact ⟨hL,fun _ ht => (he _ ht).1⟩

theorem arrival (h : Radial o κ c θ P g) (hl : Impulse.Limit o κ c M)
    (hm : Impulse.Fixed m M) (hr : Remaining R (rays g))
    (hf : Travels g m (clock o κ o.a) γ) :
    Tendsto (γ ∘ clock o κ) atTop (𝓝 (terminal o κ γ)) := by
  obtain ⟨L,hL,_⟩ := momentum h hl hm hf le_rfl
  rw [terminal,hL.limUnder_eq]
  apply tendsto_pi_nhds.mpr
  intro i; fin_cases i
  · exact (destination h hm.twist hr hf).1.comp (Reduced.top o κ)
  exact hL

theorem follows (h : Solution P g) (hp : 0 < P) (hm : 0 < m.twist) (A : ℝ) (p : Plane) :
    Travels g m A (track h hp hm A p) :=
  fun _ ht => (model h hp hm).flight ht p

def arrive (o : Turn.Orbit) (κ : ℝ) (h : Solution P g) (hp : 0 < P)
    (hm : 0 < m.twist) (p : Plane) :=
  terminal o κ (track h hp hm (clock o κ o.a) p)

theorem lift (h : Radial o κ c θ P g) (hl : Impulse.Limit o κ c M) (hm : Impulse.Fixed m M)
    (hr : Remaining R (rays g)) :
    Lift P (arrive o κ h.toSolution (period_pos h.freq) hm.twist) := by
  have ht : Tendsto (fun n : ℕ => o.a+n) atTop atTop :=
    tendsto_atTop.mpr fun b => by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b-o.a))]
        with n hn
      change b-o.a ≤ (n:ℝ) at hn
      linarith
  apply lift_limit (F := fun n =>
    (model h.toSolution (period_pos h.freq) hm.twist).launch (clock o κ o.a) (clock o κ (o.a+n)))
  · exact fun n => Pilot.System.lift _ (time_mono le_rfl (by simp) _)
  exact fun p => (arrival h hl hm hr (follows h.toSolution (period_pos h.freq) hm.twist _ p)).comp ht

theorem bound (h : Radial o κ c θ P g) (hl : Impulse.Limit o κ c M) (hm : Impulse.Fixed m M)
    (hb : |p 1| ≤ B) :
    |arrive o κ h.toSolution (period_pos h.freq) hm.twist p 1| ≤ Impulse.box M B := by
  obtain ⟨L,hL,he⟩ := momentum h hl hm
    (follows h.toSolution (period_pos h.freq) hm.twist _ p) (B := B) (by simpa using hb)
  rw [arrive,terminal,hL.limUnder_eq]
  exact he

end
end Tidal.Voyage
