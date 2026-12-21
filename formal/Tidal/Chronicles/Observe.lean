import Tidal.Chronicles.Origin

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Chronicles
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open Generic Transits
open scoped Classical
variable {o w : Orbit} {a : Train} {C x t d δ u v θ τ : ℝ} {J : ℕ → ℕ}
  {γ ψ F D : ℝ → ℝ} {V : ℝ → Particle.Velocity} {E B : Set ℝ} {R : ℕ → ℝ}

inductive Device
  | curvature
  | length (normal : Bool)

namespace Device

def events (m : Device) (o : Orbit) (γ : ℝ → ℝ) : Set ℝ :=
  match m with
  | .curvature => {t | passage (pose o t (γ t))}
  | .length _ => {t | summits o γ t}

def value (m : Device) (o : Orbit) (γ : ℝ → ℝ) (V : ℝ → Particle.Velocity) (t : ℝ) :=
  match m with
  | .curvature => Spectral.ratio (Boost.rest (pose o t (γ t)) (lapse o t (γ t)) (V t))
  | .length b => Summits.decode b o t (γ t)

def times (m : Device) (a : Train) (γ : ℝ → ℝ) :=
  match m with
  | .curvature => hit a γ false
  | .length _ => peak a γ

theorem translate (h : Later o w d) (ht : 0 ≤ t) (m : Device) :
    m.value w (shift d γ) (shift d V) t = m.value o γ V (t+d) := by
  cases m with
  | curvature => rw [value,value,h.pose ht,h.lapse ht]; rfl
  | length b =>
    simp only [value,Summits.decode,Summits.normal,Summits.scalar,Surge.observation,
      Rigidity.scalar,h.pose ht,h.lapse ht,Generic.shift]

theorem height (h : Later o w d) (ht : 0 ≤ t) (θ : ℝ) : U w t θ = U o (t+d) θ := by
  have he : w.s t = o.s (t+d) := congrFun (h.translate ht) 1
  rw [U,U,he]

theorem incidence (h : Later o w d) (ht : 0 < t) (m : Device) :
    t ∈ m.events w (shift d γ) ↔ t+d ∈ m.events o γ := by
  cases m with
  | curvature => simp only [events,mem_ofPred_eq,h.pose ht.le,Generic.shift]
  | length b =>
    change IsLocalMax (fun u => U w u (γ (t+d))) t ↔
      IsLocalMax (fun u => U o u (γ (t+d))) (t+d)
    constructor
    · intro hs
      have hl : Tendsto (fun u : ℝ => u-d) (𝓝 (t+d)) (𝓝 t) := by
        simpa only [add_sub_cancel_right] using
          (continuousAt_id' (y := t+d)).tendsto.sub_const d
      filter_upwards [hl.eventually hs,hl.eventually (eventually_gt_nhds ht)] with u hu hx
      change U w (u-d) _ ≤ U w t _ at hu
      rw [height h hx.le,height h ht.le,sub_add_cancel] at hu
      exact hu
    intro hs
    have hl : Tendsto (fun u : ℝ => u+d) (𝓝 t) (𝓝 (t+d)) :=
      (continuousAt_id' (y := t)).tendsto.add_const d
    filter_upwards [hl.eventually hs,eventually_gt_nhds ht] with u hu hx
    change U w u _ ≤ U w t _
    rw [height h hx.le,height h ht.le]
    exact hu

theorem local_stream (h : Controlled a C) (p : Path a.o γ δ) (hv : ∀ᶠ t in atTop, (V t).unit)
    (m : Device) :
    Stream a (m.times a γ) (m.events a.o γ) (m.value a.o γ V) := by
  cases m with
  | curvature => exact passages_stream h p hv
  | length b => exact summits_stream h p b

end Device

end
end Tidal.Chronicles
