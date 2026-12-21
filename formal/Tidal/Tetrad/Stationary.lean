import Tidal.Tetrad.Normal
import Tidal.Tetrad.Clock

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

open Shadow Pulse Generic
variable {a : Train} {d C L u : ℝ}

def Stationary (s : Model) (r : Reference) (x : ℝ) (a : Train) (d : ℝ) :=
  ∃ c > 0, ∀ L > 1, ∀ᶠ i in atTop, ∀ t ∈ arc a i, ∀ e : Axis → Four,
    let T := r.clock (t+d)
    let M := s.rest (T,x) e
    Ortho e → e .O = Rest.still.atAxis → event M → ∀ U ≥ r.clock (crest a i+d),
      Accurate M False L (exp (-(c*Flux.Xi T)))
        (Replica.left s x T) (Replica.elapsed s x U-Replica.elapsed s x T)

theorem normal_event (ha : a.o.a = 0) (ht : a.o.a ≤ t)
    (h : Related K (image a x t) M) (he : event M) :
    Tides.event (body a (fun _ => x) t) := by
  have hv := (Rest.normal_clock ha x).unit t (ha.ge.trans ht)
  rw [event,h.cuts.1,h.cuts.2,image,Instant.matrix,
    Boost.index hv (pose_valid ht _) (lapse_pos ht _)] at he
  exact he

theorem normal_clock (h : Replica.Normal s r x) (f : Later r.o a.o d)
    (ha : Controlled a C) (hx : sin (r.angle x) ≠ 0) :
    Stationary s r x a d := by
  obtain ⟨k,hk,hb⟩ := Sundial.normal ha (abs_pos.mpr hx) f.start (r.angle x)
  obtain ⟨z,hz⟩ := eventually_atTop.mp (Normal.left h f)
  have hp := a.diverges.comp (tendsto_sub_atTop_nat 1)
  have hs := (Orbit.sequence_atTop a.chain).comp (tendsto_sub_atTop_nat 1)
  refine ⟨k/8,by positivity,fun L hL => ?_⟩
  filter_upwards [hb L hL,hp.eventually (eventually_gt_atTop 4),
    hp.eventually (eventually_ge_atTop (4*|r.κ|)),hs.eventually (eventually_ge_atTop z)]
    with i hi h₁ h₂ ht' t ht e T₀ M₀ he hv hm U hU
  have hu := f.start.ge.trans (active ht)
  have hh := hz t (ht'.trans (arc_slot ht).1)
  have hr := Normal.observe f hu hh.1 he hv
  have hx' := normal_event f.start (active ht) hr hm
  have h0 := f.zero.le.trans (add_nonneg (hu.trans ht.2) f.time)
  have hv' : crest a i+d ≤ r.time U :=
    (r.order.le_iff_le h0 (r.time_mem U)).mp
      (by rwa [Reference.right ((r.order.monotoneOn (mem_Ici.mpr le_rfl) h0 h0).trans hU)])
  have hq := le_sub_iff_add_le.mpr hv'
  have hg := (tile (arc_slot ht)).2.1
  have hc : a.o.T t = r.o.T (t+d) := congrFun (f.translate hu) 0
  have hT : a.o.T t+r.κ = T₀ := congrArg (· + r.κ) hc
  have hd := rescale hr (hi t ⟨ht,le_rfl,hx'⟩ _ hq)
    (change_time hk (h₁.trans_le hg) (h₂.trans hg)) hh.2.1 (hh.2.2 _ (ht.2.trans hq))
  rwa [hT,sub_add_cancel,Reference.right ((r.order.monotoneOn (mem_Ici.mpr le_rfl) h0 h0).trans hU)] at hd

theorem normal (h : Replica.Normal s r x) (hs : Survey r.o C)
    (hx : sin (r.angle x) ≠ 0) (L : ℝ) :
    ∃ d ≥ L, ∃ a : Train, Later r.o a.o d ∧ Controlled a C ∧ Stationary s r x a d := by
  obtain ⟨d,_,_,_,a,hd,_,g⟩ := checkpoint hs.returns one_pos L
  have f := g.later hs.zero rfl
  exact ⟨d,hd,a,f,g.control,normal_clock h f g.control hx⟩

end
end Tidal.Tetrad
