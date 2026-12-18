import Tidal.Instant.AllSpeeds

open Set Filter Topology Real
namespace Tidal.Instant
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data

/-! Localize a physical measurement and match the observer and
the momentum descriptions of the same event. -/

def matrix (o : Orbit) (θ : ℝ → ℝ) (v : ℝ → Velocity) (t : ℝ) :=
  Boost.rest (pose o t (θ t)) (lapse o t (θ t)) (v t)

def imageAt (b : Train) (a : Mark) (p : ℝ → Plane) :=
  matrix b.o (fun t => p t 0) (Particle.velocity b.o a p)

def sampleAt (b : Train) (p : ℝ → Plane) (t : ℝ) := pose b.o t (p t 0)

structure Visit {ι : Type} (s : Scale ι) (b : Train) (j : ι → ℕ) (t : ι → ℝ)
    (C : ℝ) : Prop where
  epoch : Epoch s (fun _ => b) j C
  window : ∀ᶠ i in s.u, Window b (j i) (t i) C
  starts : ∀ᶠ i in s.u, Start b.o (s.height i) (t i)

variable {ι : Type} {s : Scale ι} {b : Train} {a : Mark} {p : ℝ → Plane}
  {C δ : ℝ} {t u : ι → ℝ} {j : ι → ℕ}

theorem visit {w : Ultrafilter ι}
    (ht : Tendsto (current (fun _ => b) j) w atTop)
    (hw : ∀ᶠ i in w, Window b (j i) (t i) C) : Visit (fine ht) b j t C :=
  ⟨fine_epoch (hw.mono fun _ h => h.toControlled) ht,hw,
    (hw.and (ht.eventually (begin_late C))).mono fun i h => h.2 b (j i) (t i) rfl h.1⟩

theorem ratio {f g d : ι → ℝ} {x : s.K} (hx : 0 < x)
    (hf : Read s (fun i => f i*d i) x) (hg : Read s (fun i => g i*d i) x) :
    Read s (fun i => f i/g i-1) 0 := by
  have hh := hf.div hg hx.ne'
  rw [div_self hx.ne'] at hh
  refine (hh.eq_of_sub (Read.one s) rfl).congr ?_
  filter_upwards [hg.nonzero hx.ne'] with i hi
  simp only [mul_div_mul_right _ _ (right_ne_zero_of_mul hi)]

def cut (low : Bool) (r : Polar) := if low then passage r else finish r

theorem cut.event {low : Bool} {r : Polar} (h : cut low r) : event r := by
  cases low
  · exact .inr h
  exact .inl h

namespace Visit
variable (v : Visit s b j t C)
include v

theorem delay (hu : ∀ᶠ i in s.u, crest b (j i) ≤ u i) :
    ∀ᶠ i in s.u, edge s (fun _ => b.o) t i ≤ u i := by
  filter_upwards [v.starts,v.epoch.control,v.epoch.height,v.window,hu] with i h hc hh hw he
  by_contra! h'
  have hx := (h.sweep (u := crest b (j i)) ⟨hw.arc.2,he.trans h'.le⟩).1
  linarith only [crest_high hc.late (j i),h.pos,hx,hh]

theorem read (p : ℝ → Plane) :
    ∃ x : Core s.K, ∃ h z n, View s (fun _ => b) j x t (fun i => p (t i) 0) h z ∧
      Sample s (fun i => sampleAt b p (t i)) n x.H 0 x.P h z ∧ Local s b.o t x.H := by
  obtain ⟨x,m⟩ := v.epoch.base
  obtain ⟨h,z,n,D,hv,hm⟩ := central_window v.epoch m v.window (fun i => p (t i) 0)
  have r : Local s b.o t x.H := ⟨v.starts,hm.rH,m.sweep.pos⟩
  have hD := (hm.rD.pow 2).eq (r.wall r.initial).2.2.2
    (v.starts.mono fun _ hi => sq_sqrt (b.o.φpos hi.active).le)
  rw [sq_eq_zero_iff.mp hD] at hm
  exact ⟨x,h,z,n,hv,hm,r⟩

theorem light (p : ℝ → Plane) :
    ∀ᶠ i in s.u, 0 < lapse b.o (t i) (p (t i) 0) :=
  v.starts.mono fun _ h => lapse_pos h.active _

theorem power (p₀ : Traveller b.o a p C)
    (he : ∀ᶠ i in s.u, event (sampleAt b p (t i))) :
    Read s (fun i => balance (imageAt b a p (t i))-1) 0 := by
  obtain ⟨_,_,_,_,hv,hm,r⟩ := v.read p
  obtain ⟨_,hf⟩ := p₀.boost r r.initial
  exact (equal_power hm hv.sweep hf (v.light p) (hv.nonzero he)).eq_of_sub (Read.one s) rfl

omit v in
theorem calibrate {x : Core s.K} {h z : s.K} {V : ι → Velocity}
    (hv : View s (fun _ => b) j x t (fun i => p (t i) 0) h z)
    (hv' : ∀ᶠ i in s.u, (V i).unit) (low : Bool)
    (he : ∀ᶠ i in s.u, cut low (sampleAt b p (t i))) :
    z ≠ 0 ∧ x.y h =
      Pencil.center x.α x.β (mate low x.α x.β) ∧
    0 < x.y h ∧ x.y h < x.k ∧
    Read s (fun i => shape (Boost.rest (sampleAt b p (t i))
      (lapse b.o (t i) (p (t i) 0)) (V i)) low) x.q := by
  have hm := hv.recover (he.mono fun _ hi => hi.event)
  have hy := hv.sweep.centers
  refine ⟨hv.nonzero (he.mono fun _ hi => hi.event),?_,?_,?_,hm.congr ?_⟩
  · cases low
    · exact (hv.positive he).2.1
    exact (hv.negative he).2.1
  · cases low
    · rw [(hv.positive he).2.1]; exact hy.1.trans hy.2.2
    rw [(hv.negative he).2.1]; exact hy.1
  · cases low
    · rw [(hv.positive he).2.1]; exact hv.sweep.end_era (hv.positive he).2.2.1
    rw [(hv.negative he).2.1]; exact hy.2.1
  filter_upwards [he,hv',hv.location] with i hi hu ht
  have hr : (sampleAt b p (t i)).valid := pose_valid (active ht) _
  have hl := lapse_pos (active ht) (p (t i) 0)
  cases low
  · have hd : finish (sampleAt b p (t i)) := hi
    change Spectral.recover (S (sampleAt b p (t i))) = _
    rw [shape_eq hu hr hl hd,Spectral.recover,if_neg (not_lt.mpr (zero_le_one.trans hd.2.le))]
  rw [shape,if_pos rfl,Boost.index hu hr hl]
  rfl

theorem predict (low : Bool) (p₀ : Traveller b.o a p C)
    (he : ∀ᶠ i in s.u, cut low (sampleAt b p (t i)))
    (hδ : 0 < δ) (hs : ∀ᶠ i in s.u, δ ≤ |sin (p (t i) 0)|)
    (hu : ∀ᶠ i in s.u, crest b (j i) ≤ u i) :
    (∀ᶠ i in s.u, finite (imageAt b a p (t i)) low) ∧
    Read s (fun i => 1/(result (imageAt b a p (t i)) low).G) 0 ∧
    Read s (fun i => prediction (imageAt b a p (t i)) low/remaining b.o a p (t i)-1) 0 ∧
    Read s (fun i => prediction (imageAt b a p (t i)) low/
      (elapsed b.o a p (u i)-elapsed b.o a p (t i))-1) 0 := by
  obtain ⟨x,h,z,n,hv,hm,r⟩ := v.read p
  obtain ⟨_,hf⟩ := p₀.boost r r.initial
  obtain ⟨hz,hy,_,_,hq⟩ := calibrate hv hf.timelike low he
  obtain ⟨hh,hg,hp,ht⟩ := local_scale low hm hv.sweep hf (v.light p) hz hy hq r.sound
  have left := time_left p₀ r hm.rn hm.rP hm.rh hδ hs
  exact ⟨hh,hg,ratio hp ht left,ratio hp ht (interval p₀ r hδ hs (v.delay hu) left)⟩

end Visit

end
end Tidal.Instant
