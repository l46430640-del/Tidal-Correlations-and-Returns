import Tidal.Tetrad.Balance
import Tidal.Tetrad.Scale

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tetrad
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Tidal.Frame Tides
open Particle (Velocity)
open Boost (Four)
open Gauge (Ortho Rotation parity spatial)
open scoped Classical Matrix
variable {s : Model} {r : Reference} {K t x T : ℝ} {M N U : Mat} {v : Velocity} {e : Axis → Four}

open Pilot (Plane)
open FreeFall (track tangentAt)
open Transport Scattering
variable {μ q ξ : Plane} {l d C L : ℝ}

open Shadow Pulse Generic
variable {a : Train} {A y : ℝ} {b : Letter.Logbook A C y}

def event (M : Mat) := Generic.lower (special M) ∨ Generic.upper (special M)

def Timed (s : Model) (r : Reference) (μ q : Plane) (a : Train) (d : ℝ) :=
  ∃ c > 0, ∀ L > 1, ∀ᶠ i in atTop, ∀ t ∈ arc a i, ∀ e,
    let T := r.clock (t+d)
    let N := reading s μ q T e
    Attached s μ q T e → event N → ∀ U ≥ r.clock (crest a i+d),
      Accurate N (Fast s μ q) L (exp (-(c*Flux.Xi T)))
        (remaining s μ q T) (elapsed s μ q U-elapsed s μ q T)

theorem close (h : Radial s r) (hw : Optical.Travel r.o l) (ht : 0 ≤ t)
    (he : Attached s μ q (r.clock t) e) {u c : ℝ} (hu : 0 ≤ u) (hc : 0 < c)
    (h₁ : 4 < r.o.T t) (h₂ : 4*|r.κ| ≤ r.o.T t)
    (hr : Sundial.Result r.o (angle s r μ q) (velocity s r μ q) (Fast s μ q) L c t u) :
    Accurate (reading s μ q (r.clock t) e) (Fast s μ q) L
      (exp (-(c/8*Flux.Xi (r.clock t)))) (remaining s μ q (r.clock t))
      (elapsed s μ q (r.clock u)-elapsed s μ q (r.clock t)) := by
  exact rescale (attached h ht he) hr (change_time hc h₁ h₂) (remaining_eq h hw ht μ q)
    (by rw [elapsed_eq h ht,elapsed_eq h hu,sub_div])

theorem before (h : Radial s r) {u : ℝ} (hu : 0 ≤ u) (hT : r.clock u ≤ T) :
    r.clock (r.time T) = T ∧ u ≤ r.time T :=
  ⟨h.earlier ((h.after hu).trans hT),by
    rw [← r.order.le_iff_le (h.zero.le.trans hu) (r.time_mem T),h.earlier ((h.after hu).trans hT)]
    exact hT⟩

theorem timer (h : Radial s r) (hw : Optical.Travel r.o l)
    (f : Excerpt r.o (angle s r μ q) (velocity s r μ q) d b) : Timed s r μ q b.a d := by
  obtain ⟨c,hc⟩ := branch h hw f
  have hh := Sundial.timing f c
  rw [hc] at hh
  obtain ⟨k,hk,hb⟩ := hh
  have hp := b.a.diverges.comp (tendsto_sub_atTop_nat 1)
  refine ⟨k/8,by positivity,fun L hL => ?_⟩
  filter_upwards [hb L hL,hp.eventually (eventually_gt_atTop 4),
    hp.eventually (eventually_ge_atTop (4*|r.κ|))] with i hi h₁ h₂ t ht e T₀ N₀ he hm T hT
  have ht' := f.starts.start.ge.trans (active ht)
  have ha := add_nonneg ht' f.starts.time
  have hx := attached h ha he
  have hz : Sundial.Reading r.o (angle s r μ q) (velocity s r μ q) (t+d) := by
    change event (reading s μ q (r.clock (t+d)) e) at hm
    rwa [event,hx.cuts.1,hx.cuts.2] at hm
  have hf : b.a.o.T t = r.o.T (t+d) := congrFun (f.starts.translate ht') 0
  have hg := ((tile (arc_slot ht)).2.1.trans_eq hf)
  have hd : 0 ≤ crest b.a i+d := add_nonneg (ht'.trans ht.2) f.starts.time
  obtain ⟨hu,hv⟩ := before h hd hT
  have hr := close h hw ha he (hd.trans hv) hk (h₁.trans_le hg) (h₂.trans hg)
    (hi t ht hz _ hv)
  rwa [hu] at hr

end
end Tidal.Tetrad
