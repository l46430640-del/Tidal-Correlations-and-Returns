import Tidal.Rest.Reading

open Set Filter Topology Real
namespace Tidal.Rest
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data Instant

variable {ι : Type} {s : Scale ι} {o : Orbit} {θ : ℝ → ℝ} {v : ℝ → Velocity}
  {t u : ι → ℝ} {δ : ℝ} {H P h : s.K}
variable {b : Train} {C c : ℝ} {j : ι → ℕ} {low : Bool}

def Predicts (s : Scale ι) (o : Orbit) (θ : ℝ → ℝ) (v : ℝ → Velocity)
    (t u : ι → ℝ) (low : Bool) (fast : Prop) :=
  let W i := matrix o θ v (t i)
  let F i := forecast (W i) low
  (∀ᶠ i in s.u, finite (W i) low ∧ (fast ↔ 2 ≤ (result (W i) low).G)) ∧
    Read s (fun i => 1/(result (W i) low).G - if fast then 0 else 1) 0 ∧
    Read s (fun i => F i/Duration.left o θ v (t i)-1) 0 ∧
    Read s (fun i => F i/(proper o θ v (u i)-proper o θ v (t i))-1) 0

theorem rest (w : Quiet b.o θ v) (r : Visit s b j t C)
    (he : ∀ᶠ i in s.u, cut low (pose b.o (t i) (θ (t i)))) (hd : Depth s θ t δ)
    (hu : ∀ᶠ i in s.u, crest b (j i) ≤ u i) :
    Predicts s b.o θ v t u low False := by
  let p (y : ℝ) : Plane := ![θ y,0]
  obtain ⟨x,h,z,n,hv,hm,hr⟩ := r.read p
  have hp := w.slow hr hd hr.initial
  obtain ⟨hz,hy,hy',hk,hq⟩ := Visit.calibrate (p := p) hv hp.unit low he
  obtain ⟨hf,hg,hs⟩ := hp.units hm hv.sweep (r.light p) hr.sound hz hy hq
  obtain ⟨ε,hε⟩ := fit hv hm hy hy' hk hq
  obtain ⟨a,ha,h₁,h₂,h₃⟩ := hε.total_time w hr hd (r.delay hu)
  have ht := hg.lt (Read.two s) one_lt_two
  have hc : Read s (fun i => forecast (matrix b.o θ v (t i)) low*
      (b.o.h (t i)/lapse b.o (t i) (θ (t i)))) a := by
    have hh := hs.mul h₁
    rw [one_mul] at hh
    refine hh.congr ?_
    filter_upwards [ht] with i hi
    change (result (matrix b.o θ v (t i)) low).G < 2 at hi
    rw [forecast,if_pos hi,estimate]
    exact mul_right_comm _ _ _
  have hg' := (Read.one s).div hg one_ne_zero
  rw [div_one] at hg'
  refine ⟨(hf.and ht).mono fun _ hi => ⟨hi.1,iff_of_false id hi.2.not_ge⟩,
    ?_,Instant.ratio ha hc h₂,Instant.ratio ha hc h₃⟩
  simp only [if_false]
  exact hg'.eq_of_sub (Read.one s) rfl

theorem gain_pos {M : Mat} (h : finite M low) : 0 < (result M low).G := by
  obtain ⟨x,y,z,hx⟩ := h
  rw [hx.read]
  simp only [extract,Optics.gain,Optics.weight]
  positivity

theorem fast {a : Mark} {p : ℝ → Plane} (w : Traveller b.o a p C) (r : Visit s b j t C)
    (he : ∀ᶠ i in s.u, cut low (sampleAt b p (t i))) (hd : Depth s (fun y => p y 0) t δ)
    (hu : ∀ᶠ i in s.u, crest b (j i) ≤ u i) :
    Predicts s b.o (fun y => p y 0) (velocity b.o a p) t u low True := by
  obtain ⟨hf,hg,h₁,h₂⟩ := r.predict low w he hd.1 hd.2 hu
  have ht : ∀ᶠ i in s.u, 2 ≤ (result (imageAt b a p (t i)) low).G := by
    filter_upwards [hf,hg.lt (Read.one s).half (by positivity)] with i hi hh
    rw [div_lt_div_iff₀ (gain_pos hi) two_pos,one_mul,one_mul] at hh
    exact hh.le
  refine ⟨(hf.and ht).mono fun _ hi => ⟨hi.1,iff_of_true trivial hi.2⟩,?_,h₁.congr ?_,h₂.congr ?_⟩
  · simp only [if_true,sub_zero]; exact hg
  all_goals
    filter_upwards [ht] with i hi
    unfold imageAt at hi
    simp only [forecast,if_neg hi.not_gt,remaining,imageAt,Instant.elapsed]

theorem any_geodesic (hw : Tail b.o C) (hv : Geodesic b.o θ v) (r : Visit s b j t C)
    (he : ∀ᶠ i in s.u, cut low (pose b.o (t i) (θ (t i)))) (hd : Depth s θ t δ)
    (hu : ∀ᶠ i in s.u, crest b (j i) ≤ u i) (c : ℝ) :
    Predicts s b.o θ v t u low (moving b.o c (θ 0) (v 0)) := by
  by_cases hm : moving b.o c (θ 0) (v 0)
  · rw [eq_true hm]
    have hh := fast (low := low) (δ := δ) (represent hw hv hm) r he hd hu
    have hθ : (fun y => Particle.reduce b.o θ v y 0) = θ := by funext; rfl
    rw [hθ] at hh
    change Predicts s b.o θ (replica b.o c θ v) t u low True at hh
    have ht := r.starts.mono fun i hi => image_eq hv c (hv.zero.ge.trans hi.active)
    refine ⟨(hh.1.and ht).mono fun i h => by simpa only [← h.2] using h.1,
      hh.2.1.congr ?_,hh.2.2.1.congr ?_,hh.2.2.2.congr ?_⟩
    all_goals
      filter_upwards [ht] with i hi
      simp only [hi,Duration.left,Duration.stop,exact_replica hv c]
  rw [eq_false hm]
  exact rest (exceptional hw hv hm) r he hd hu

end
end Tidal.Rest
