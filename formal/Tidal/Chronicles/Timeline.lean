import Tidal.Chronicles.Observe

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Chronicles
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open Generic Transits
open scoped Classical
variable {o w : Orbit} {a : Train} {C x t d δ u v θ τ : ℝ} {J : ℕ → ℕ}
  {γ ψ F D : ℝ → ℝ} {V : ℝ → Particle.Velocity} {E B : Set ℝ} {R : ℕ → ℝ}

def Live (a : Train) (d : ℝ) (R : ℕ → ℝ) (E : Set ℝ) (F : ℝ → ℝ) :=
  Stream a R (since d E) (shift d F)

theorem transport {G : ℝ → ℝ} {S : Set ℝ} (s : Stream a R S G)
    (he : ∀ᶠ t in atTop, t ∈ S ↔ t+d ∈ E) (hf : G =ᶠ[atTop] shift d F) :
    Live a d R E F := by
  refine ⟨s.inside,fun b hb => ?_,?_⟩
  · filter_upwards [s.precise b hb,(s.lists univ).diverges.eventually hf] with i hi hv
    simp only [Function.comp_apply] at hi ⊢
    rwa [← hv]
  filter_upwards [s.counts,Transits.tail a he] with i hi he'
  exact ⟨hi.1, fun t ht => (he' t ht).symm.trans (hi.2 t ht)⟩

namespace Origin
variable (e : Origin o C d a x J)
include e

theorem stream (p : Path o γ δ) (hv : ∀ᶠ t in atTop, (V t).unit) (m : Device) :
    Live a d (m.times a (shift d γ)) (m.events o γ) (m.value o γ V) := by
  have hh : ∀ᶠ s in atTop, (shift d V s).unit :=
    (tendsto_atTop_add_const_right atTop d tendsto_id).eventually hv
  exact transport (Device.local_stream e.control (journey e.later p) hh m)
    ((eventually_gt_atTop 0).mono fun _ ht => m.incidence e.later ht)
    ((eventually_ge_atTop 0).mono fun _ ht => m.translate e.later ht)

theorem clock :
    (fun s => log (a.o.T s)) =ᶠ[atTop] shift d (fun s => log (o.T s)) := by
  filter_upwards [eventually_ge_atTop 0] with s hs
  exact congrArg Real.log (show a.o.T s = o.T (s+d) from congrFun (e.later.translate hs) 0)

theorem area (h : Live a d R E F) (hu : 1 ≤ u) (hv : u ≤ v)
    (hl : Ioo u v ⊆ B) (hh : B ⊆ Icc u v) :
    Latitude.Frequency (samples E F B) (fun t => log (o.T t)) (6*(log v-log u)/π^2) :=
  restart (Stream.area h e.chain e.control.tail e.typical hu hv hl hh) e.clock

theorem flight (hg : Particle.Geodesic o γ V) (hτ : 0 < τ) :
    Tendsto (fun s => log (log (τ/Duration.left o γ V s))/log (o.T s)) atTop (𝓝 1) := by
  apply Generic.unshift (t := d)
  have hv : Particle.Geodesic a.o (shift d γ) (shift d V) := e.later.geodesic hg
  apply (Summits.flight_limit e.control.tail hτ hv).congr'
  filter_upwards [eventually_ge_atTop 0,e.clock] with s hs hc
  rw [hc,e.later.balance e.control.tail hg hs]
  rfl

theorem normal (hD : ∀ᶠ t in atTop, HasDerivAt D (lapse o t θ) t) (hτ : 0 < τ) :
    Tendsto (fun s => log (log (τ/Summits.remaining D s))/log (o.T s)) atTop (𝓝 1) := by
  have hs : Tendsto (fun v => v+d) atTop atTop :=
    tendsto_atTop_add_const_right atTop d tendsto_id
  have hg : ∀ᶠ t in atTop, HasDerivAt (shift d D) (lapse a.o t θ) t := by
    filter_upwards [eventually_ge_atTop 0,hs.eventually hD] with t ht hv
    rw [e.later.lapse ht]
    exact hv.comp_add_const t d
  obtain ⟨u,hu⟩ := eventually_atTop.mp (hD.and (eventually_ge_atTop o.a))
  obtain ⟨L,hl,_⟩ := Surge.lifetime (hu u le_rfl).2 fun t ht => (hu t ht).1
  have he : Tendsto (shift d D) atTop (𝓝 L) := hl.comp hs
  apply Generic.unshift (t := d)
  apply (Summits.normal_limit e.control.tail hτ hg).congr'
  filter_upwards [e.clock] with s hc
  simp only [Summits.remaining,he.limUnder_eq,hc,Generic.shift,hl.limUnder_eq]

end Origin

end
end Tidal.Chronicles
