import Tidal.Isolation.Speed
import Tidal.Tetrad.Sweep

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Isolation
noncomputable section
open scoped NNReal

open scoped Classical ContDiff
open Volterra
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Tidal.Frame Geometry Replica Transport Tetrad
open Pilot (Plane)
open FreeFall (track)
open Generic
variable {s : Model} {r : Reference} {A C d y T t : ℝ}
    {b : Letter.Logbook A C y} {μ q : Plane} {x : ℝ}

variable (h : Radial s r)
include h

theorem carry {S U : Set ℝ} (hS : ∀ t ∈ S, t ∈ Icc s.A T)
    (hf : ∀ a, {t ∈ Icc 0 a | t ∈ U}.Finite)
    (he : ∀ t > 0, r.clock t ∈ S → t ∈ U) : S.Finite := by
  apply (((hf (r.time T)).image r.clock).insert s.A).subset
  intro t ht
  obtain ⟨ha,hb⟩ := hS t ht
  rcases ha.eq_or_lt with heq|hp
  · exact .inl heq.symm
  have hm := h.earlier ha
  have hu : 0 < r.time t :=
    (r.order.lt_iff_lt h.zero.le (r.time_mem t)).mp (by rwa [h.start,hm])
  have hl : r.time t ≤ r.time T :=
    (r.order.le_iff_le (r.time_mem t) (r.time_mem T)).mp
      (by rwa [hm,h.earlier (ha.trans hb)])
  exact .inr ⟨r.time t,⟨⟨hu.le,hl⟩,he _ hu (hm.symm ▸ ht)⟩,hm⟩

theorem locations {γ α : ℝ → ℝ} (hc : Causal r.o α)
    (ha : ∀ t ≥ 0, α t = r.angle (γ (r.clock t))) (T : ℝ) :
    {t ∈ Icc s.A T | IsLocalExtr (Tetrad.size s γ) t}.Finite ∧
    ∀ k, {t ∈ Icc s.A T | Tetrad.size s γ t = k}.Finite := by
  have hu (t) (ht : 0 ≤ t) : MotionPeak.length r.o α t = Tetrad.size s γ (r.clock t) := by
    rw [MotionPeak.length,ha t ht]
    exact (h.potentials ht _).1
  constructor
  · apply carry h (fun _ ht => ht.1) (U := {t | IsLocalExtr (MotionPeak.length r.o α) t})
      hc.extremes
    intro t ht hh
    have hh' : Tendsto r.clock (𝓝 t) (𝓝 (r.clock t)) :=
      (Reference.clock_diff (h.zero.le.trans ht.le)).continuousAt
    rcases hh.2 with hm|hm
    · left
      filter_upwards [hh'.eventually hm,Ici_mem_nhds ht] with v hv hp
      rw [hu v hp,hu t ht.le]
      exact hv
    right
    filter_upwards [hh'.eventually hm,Ici_mem_nhds ht] with v hv hp
    rw [hu v hp,hu t ht.le]
    exact hv
  intro k
  exact carry h (fun _ ht => ht.1) (U := {t | MotionPeak.length r.o α t = k})
    (fun a => hc.level a k) fun t ht hh => (hu t ht.le).trans hh.2

theorem labels (x : ℝ) (T : ℝ) :
    {t ∈ Icc s.A T | IsLocalExtr (Replica.length s x) t}.Finite ∧
    ∀ k, {t ∈ Icc s.A T | Replica.length s x t = k}.Finite :=
  locations h (γ := fun _ => x) (normal h.zero (r.angle x)) (fun _ _ => rfl) T

theorem observers (μ q : Plane) (T : ℝ) :
    {t ∈ Icc s.A T | IsLocalExtr (Tetrad.size s (track s μ q)) t}.Finite ∧
    ∀ k, {t ∈ Icc s.A T | Tetrad.size s (track s μ q) t = k}.Finite :=
  locations h (γ := track s μ q) (moving (h.flight μ q).projects)
    (fun _ ht => (h.normalized ht μ q).1) T

end
end Tidal.Isolation
