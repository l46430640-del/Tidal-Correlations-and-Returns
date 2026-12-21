import Tidal.Replica.Normal
import Tidal.Chronicles.Histogram
import Tidal.Chronicles.AnyTime

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Records
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Replica
open Chronicles Transits Generic
open scoped ContDiff ENat Classical
variable {s : Model} {r : Reference} {x y t T a b E P d C δ τ : ℝ} {G W : World}
  {A J B : Set ℝ} {p : Weaver.Point} {γ ψ F D Z Q : ℝ → ℝ} {R U : ℕ → ℝ}

/-- Agreement of event tests and readings after restoring the physical area clock. -/
structure Match (r : Reference) (A : Set ℝ) (F : ℝ → ℝ) (J : Set ℝ) (Z : ℝ → ℝ) : Prop where
  hits : ∀ᶠ t in atTop, t ∈ A ↔ r.clock t ∈ J
  same : ∀ᶠ t in atTop, F t = Z (r.clock t)

def Window (r : Reference) (a : ℝ) (A J : Set ℝ) :=
  r.o.a ≤ a ∧ ∀ t ≥ a, t ∈ A ↔ r.clock t ∈ J

theorem Match.late (h : Match r A F J Z) : ∀ᶠ a in atTop, Window r a A J := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h.hits
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop r.o.a] with a ha ht
  exact ⟨ht,fun t hh => hN t (ha.trans hh)⟩

theorem Match.sample (h : Match r A F J Z) (B : Set ℝ) :
    Match r (samples A F B) F (samples J Z B) Z := by
  refine ⟨?_,h.same⟩
  filter_upwards [h.hits,h.same] with t hi he
  simp only [samples,mem_inter_iff,mem_preimage,hi,he]

theorem back (ha : r.o.a ≤ a) (ht : r.clock a ≤ T) :
    a ≤ r.time T ∧ r.clock (r.time T) = T := by
  have hf := Reference.right ((r.order.monotoneOn self_mem_Ici ha ha).trans ht)
  exact ⟨(r.order.le_iff_le ha (r.time_mem T)).mp (hf.symm ▸ ht),hf⟩

theorem Window.restrict (h : Window r a A J) (hb : a ≤ b) : Window r b A J :=
  ⟨h.1.trans hb,fun _ hh => h.2 _ (hb.trans hh)⟩

theorem Window.segment (h : Window r a A J) (hb : r.o.a ≤ b) :
    BijOn r.clock (A ∩ Ico a b) (J ∩ Ico (r.clock a) (r.clock b)) := by
  refine ⟨fun t ht => ?_,r.order.injOn.mono (fun t ht => h.1.trans ht.2.1),?_⟩
  · have hu := h.1.trans ht.2.1
    exact ⟨(h.2 t ht.2.1).mp ht.1,r.order.monotoneOn h.1 hu ht.2.1,r.order hu hb ht.2.2⟩
  intro T hT
  obtain ⟨ha,he⟩ := back h.1 hT.2.1
  exact ⟨r.time T,⟨(h.2 _ ha).mpr (by rw [he]; exact hT.1),ha,
    (r.order.lt_iff_lt (r.time_mem _) hb).mp (by rw [he]; exact hT.2.2)⟩,he⟩

end
end Tidal.Records
