import Tidal.Returns.Brief

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State Geometry Quadrature
variable {x : State} {A κ K c θ P : ℝ} {b : Marked.Base} {s r : Model} {o : Orbit}

open Replica
open Landing (clock)
variable {t u B β q : ℝ} {f : ℝ → State}

variable {δ : ℝ}

/-- Sharpness survives restriction to a prescribed initial area, marking,
frequency and arbitrarily short interval in the physical area clock.
The same metric violates both proposed improvements. -/
theorem short_counter (hq : Kinetic.Critical q) (hc : q^2 < β) (hδ : 0 < δ)
    (hp : exp κ*P = 2*π) (hk : 0 < K) (hb : Regularity.Start P b) (A c θ : ℝ) :
    ∃ (s : Model) (o : Orbit) (B : ℝ), s.A = A ∧ s.K = K ∧ s.b = b ∧ s.P = P ∧
      Initial s o κ c θ ∧ B ∈ Ioo A (A+δ) ∧
      let f := state s κ θ
      f A 1 = 0 ∧ kinetic f A B < β*total f A B ∧ bound f β A B < amplitudeSq (f A) := by
  obtain ⟨w,u,ha,ht,hz,hu,hu',hw,hr⟩ := violation hq hc hδ (A-κ)
  obtain ⟨s,hP,hK,hb,hi⟩ := realize w c θ hp hk hb
  have he : clock w κ 0 = A := by rw [clock,ht,sub_add_cancel]
  have ht₀ : w.a ≤ 0 := ha.le
  have hu₀ : w.a ≤ u := ha.le.trans hu.le
  have hv := hi.radial
  refine ⟨s,w,clock w κ u,hi.time.symm.trans (by rw [ha,he]),hK,hb,hP,hi,?_,?_⟩
  · unfold clock
    exact ⟨by linarith only [hu'.1],by linarith only [hu'.2]⟩
  · dsimp only
    rw [← he,prices hv ht₀ hu₀,along hv ht₀,chart_amp ht₀,
      ← sub_neg,integral hv (Evolves.smooth hi.deriv).continuous ht₀ hu.le]
    exact ⟨hz,hw,hr⟩

theorem optimal_fraction :
    ∃ α ∈ Ioo (3/8:ℝ) (1/2),
      IsLeast (Set.range fun t : Set.Ioi (0:ℝ) =>
        (∫ x in (0:ℝ)..(t:ℝ), cos x^2)/(t:ℝ)) α ∧
      (∀ {s o κ c θ A B}, Initial s o κ c θ → A ≤ B →
        let f := state s κ θ
        f A 1 = 0 →
        α*total f A B ≤ kinetic f A B ∧ amplitudeSq (f A) ≤ bound f α A B) ∧
      ∀ {β δ κ P K b}, α < β → 0 < δ → exp κ*P = 2*π → 0 < K → Regularity.Start P b →
        ∀ A c θ, ∃ (s : Model) (o : Orbit) (B : ℝ),
          s.A = A ∧ s.K = K ∧ s.b = b ∧ s.P = P ∧ Initial s o κ c θ ∧ B ∈ Ioo A (A+δ) ∧
          let f := state s κ θ
          f A 1 = 0 ∧ kinetic f A B < β*total f A B ∧ bound f β A B < amplitudeSq (f A) := by
  obtain ⟨q,h,hq⟩ := Kinetic.critical
  refine ⟨q^2,⟨hq,by linarith only [h.gap]⟩,h.minimum,?_,?_⟩
  · intro s o κ c θ A B hs hu
    exact fun hz => hs.measured h hz hu
  · exact fun hc hd hp hk hb => short_counter h hc hd hp hk hb

end
end Tidal.Returns
