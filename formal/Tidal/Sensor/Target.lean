import Tidal.Guard.Alteration
import Tidal.Liouville.Proper
import Tidal.Particle.Redshift
import Tidal.Sensor.Threshold
import Tidal.Assembly.Records

open Set Filter Topology Real
namespace Tidal.Letter.Sensor
noncomputable section
open Turn (Orbit)
open Shadow (Train)
open Tidal.Frame Tides Spectral Optics Precision Pulse

-- Reach any unit velocity at a prescribed event by shooting back on
-- the (angle, transverse momentum) plane with the two momenta fixed.
private theorem shoot {o : Orbit} {t : ℝ} (h : o.a = 0) (ht : 0 ≤ t) (c x : ℝ)
    {v : Particle.Velocity} (hv : v.unit) :
    ∃ (θ : ℝ → ℝ) (w : ℝ → Particle.Velocity),
      Particle.Geodesic o θ w ∧ θ t = x ∧ w t = v := by
  let m := Particle.mark o c (Particle.first o t x v) (Particle.second o c t x v)
  obtain ⟨p,hp⟩ := (Liouville.bijective m (Turn.State.chart o 0) ht).2 ![x,Particle.transverse o t x v]
  change Particle.path o m p t = _ at hp
  refine ⟨_,_,(Particle.flies h m p).projects,congrFun hp 0,?_⟩
  rw [Particle.velocity,hp]
  exact Particle.inverse (h.le.trans ht) c x v hv

private theorem physicalTide {r : Polar} (hr : r.valid) (ℓ : ℝ) :
    Tide (physical r ℓ) := by
  rw [physical_eq hr]
  apply Tide.scale
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simpa [Tides.A,Matrix.trace,Fin.sum_univ_succ,Frame.Sym.entry,add_assoc] using Tides.trace (data r)

variable {A C x δ d σ l y : ℝ} {u : Flux.Base} {a : Train} {I : Set ℝ}

private theorem center (p : Design δ d C σ u) (hl : l ∈ Selection.selected C σ u)
    (ha : Selection.Launch a (Selection.datum u l))
    {θ : ℝ → ℝ} {w : ℝ → Particle.Velocity} {t : ℝ}
    (hg : Particle.Geodesic a.o θ w) (ht : 0 ≤ t) : |θ t-θ 0| ≤ 1/4 := by
  have hp : Data.Path a.o θ := by
    apply Data.path (Data.tail p.family hl ha)
    intro s hs
    obtain ⟨v,hv,he⟩ := travels hg _ hs
    refine ⟨_,he,?_⟩
    rw [abs_mul,abs_of_pos (a.o.rpos hs)]
    exact mul_le_of_le_one_right (a.o.rpos hs).le hv
  have hb := hp hg.zero.le ht
  have h₀ := Data.launch_budget ha
  rw [hg.zero] at h₀
  rw [h₀] at hb
  have hh : 0 < Data.budget a.o t := Data.reach_pos _
  linarith only [hb,hh,p.small,p.arcs.buffer_le]

/-- Both sides of the inverse square law at one and the same bit
event. The price of reporting a different index is of order 1/L^2
under a launch cap L. Constants may depend on the event and target. -/
def Exposed (F : Rider I → Logbook A C x) (i : ℕ) (y : ℝ) :=
  ∃ t ≥ 0,
    (∀ τ > 0, ∃ k > 0, ∀ (r : Rider I) {g}, Actual g (F r) →
      (F r).w.bit i = t → (F r).θ t = y → ∀ (f : Axes (F r)) (N : Mat),
        let W := f.weyl g ((F r).beat i)
        r.v.G^2*weight (W-N) < k → Precision.invariant N ≠ 0 ∧ ‖special N-special W‖ < τ) ∧
    ∀ z : ℂ, ∃ K > 0, ∀ μ > 0, ∀ᶠ L : ℝ in atTop, ∃ (r : Rider I) (N : Mat),
      r.v.G ≤ L ∧ (F r).w.bit i = t ∧ (F r).θ t = y ∧
      Tide N ∧ Precision.invariant N ≠ 0 ∧ special N = z ∧
      ∀ {g}, Actual g (F r) →
        let W := (Axes.standard (F r)).weyl g ((F r).beat i)
        Guard.Accept W N μ ∧ L^2*weight (W-N) ≤ K ∧ Precision.invariant N = Precision.invariant W

theorem exposed (p : Design δ d C σ u) (hl : l ∈ Selection.selected C σ u)
    (ha : Selection.Launch a (Selection.datum u l))
    (F : Rider I → Logbook (u 0) C (Selection.record u l))
    (hf : ∀ r, (F r).a = a ∧ (F r).θ 0 = r.x ∧ (F r).start = r.v)
    (hx : y ∈ Data.first d ∪ Data.second d) (hy : ∀ x, |y-x| ≤ 1/4 → x ∈ I)
    (i : ℕ) : Exposed F i y := by
  obtain ⟨j,hj⟩ := Timing.chain p.family hl ha
  have hc : travelling a.o (fun _ => y) := fun t _ =>
    ⟨0,by simp,by simpa using hasDerivAt_const t y⟩
  have H := p.through hl ha hc hx
  obtain ⟨t,ht,_⟩ := ((H (j i)).end_once (by have := first_two hj i; omega)).mpr (hj.right i)
  have h := active ht.1
  have h₀ : 0 ≤ t := ha.start.ge.trans h
  have he : Outside (S (pose a.o t y)) := ⟨ht.2.1,.inr ht.2.2⟩
  refine ⟨t,h₀,?_,?_⟩
  · intro τ hτ
    obtain ⟨k,hk,hk'⟩ := fixed_event h₀ h he hτ
    refine ⟨k,hk,?_⟩
    intro r g hr hit hθ f N
    rw [Logbook.beat,Function.comp_apply,hit,← (hf r).2.2]
    exact hk' (congrArg Train.o (hf r).1) hθ hr f N
  let M := physical (pose a.o t y) (lapse a.o t y)
  have hm : Outside (special M) := by
    rwa [show M = physical _ _ from rfl,physical_index (pose_valid h _) (lapse_pos h _)]
  intro z
  obtain ⟨K,hK,hB⟩ := Guard.alter (physicalTide (pose_valid h _) _) hm z (exp_pos (2*a.o.h 0*t))
  refine ⟨K,hK,fun μ hμ => ?_⟩
  filter_upwards [hB μ hμ] with L hL
  obtain ⟨v,N,hv,hv',hN,hg,hB',hq,hn,hs⟩ := hL
  obtain ⟨θ,w,hw,hθ,hw'⟩ := shoot ha.start h₀ 0 y hv
  have hi : θ 0 ∈ I := hy _ (hθ ▸ center p hl ha hw h₀)
  let r : Rider I := ⟨θ 0,w 0,hi,hw.unit 0 le_rfl⟩
  let b := F r
  obtain ⟨hb,h₁,h₂⟩ := hf r
  have hb' : Particle.Geodesic a.o b.θ b.v := hb ▸ b.geodesic
  obtain ⟨hθ',hw''⟩ := hb'.unique 0 hw h₁ h₂ h₀
  have hit : b.w.bit i = t := by
    apply (b.track.full (b.j i)).single_end (b.record.bit i)
    have hu : b.j i = j i := (b.chain.code_sum i).trans (hj.code_sum i).symm
    change b.a = a at hb
    rw [Ended,hu,hb,body,hθ',hθ]
    exact ht
  refine ⟨r,N,(hw.redshift h₀).trans (by rw [hw']; exact hv'),hit,hθ'.trans hθ,hN,hn,hs,?_⟩
  intro g H
  have eh : (Axes.standard b).weyl g (b.beat i) = turn v M := by
    rw [Logbook.beat,Function.comp_apply,hit,Axes.at_age _ _ h₀]
    change Vacuum.reading g (Weaver.radius (b.point t)) (b.v t) = _
    change b.a = a at hb
    rw [H.measurement t h₀,Logbook.tide,Instant.matrix,hb,hθ',hw'',hθ,hw']
    rfl
  exact eh.symm ▸ And.intro hg ⟨hB',hq⟩

end
end Tidal.Letter.Sensor
