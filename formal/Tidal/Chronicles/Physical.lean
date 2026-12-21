import Tidal.Chronicles.Cut

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Chronicles
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open Generic Transits
open scoped Classical
variable {o w : Orbit} {a : Train} {C x t d δ u v θ τ : ℝ} {J : ℕ → ℕ}
  {γ ψ F D : ℝ → ℝ} {V : ℝ → Particle.Velocity} {E B : Set ℝ} {R : ℕ → ℝ}

open Passage

def observe (o : Orbit) (ψ : ℝ → ℝ) (t : ℝ) :=
  special (Surge.observation o t (ψ t))

def triple (o : Orbit) (ψ : ℝ → ℝ) (u v : ℝ) : Images.Triple :=
  (observe o ψ u,observe o ψ v,∫ t in u..v, action o (ψ t) t)

theorem measurement (h : Later o w d) (ht : 0 ≤ t) :
    observe o ψ (t+d) = observe w (shift d ψ) t := by
  rw [observe,observe,Surge.observation,Surge.observation,h.pose ht,h.lapse ht]
  rfl

theorem curvature (h : Later o w d) (ht : 0 ≤ t) :
    action o (ψ (t+d)) (t+d) = action w (shift d ψ t) t := by
  have hp : w.p t = o.p (t+d) := congrFun (h.translate ht) 2
  have hs : w.s t = o.s (t+d) := congrFun (h.translate ht) 1
  have hh : w.h t = o.h (t+d) := by
    rw [← Flux.chart_h (h.start.le.trans ht),h.translate ht,
      Flux.chart_h (h.zero.le.trans (add_nonneg ht h.time))]
  simp only [action,Passage.gain,Orbit.e,Orbit.j,h.area ht,hp,hs,hh,Generic.shift]

theorem attached (h : Later o a.o d) {i : ℕ} (hb : Band a i) :
    triple o ψ (incoming a i+d) (outgoing a i+d) =
      Images.triple a (shift d ψ) i := by
  have hl := h.start.ge.trans hb.left.1.active
  have hr := h.start.ge.trans hb.right.1.active
  rw [triple,measurement h hl,measurement h hr,← intervalIntegral.integral_comp_add_right]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hb.ordered.le] at ht
  exact curvature h (hl.trans ht.1)

def prior (a : Train) (R : ℕ → ℝ) (d t : ℝ) :=
  incoming a (slot R d t)+d

def next (a : Train) (R : ℕ → ℝ) (d t : ℝ) :=
  outgoing a (slot R d t)+d

theorem linked (h : Later o a.o d) (s : Live a d R E F) :
    ∀ᶠ i in atTop,
      triple o ψ (prior a R d (R i+d)) (next a R d (R i+d)) =
      Images.triple a (shift d ψ) i := by
  filter_upwards [identifies s d,bands a] with i hi hb
  rw [prior,next,hi]
  exact attached h hb

end
end Tidal.Chronicles
