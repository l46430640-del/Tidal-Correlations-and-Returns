import Tidal.Tetrad.Peak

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

variable {i : ℕ} {β δ η θ u : ℝ} {γ : ℝ → ℝ} {w : ℝ → Velocity}

/-- The estimates start simultaneously for all timelike directions
whose terminal labels stay on the indicated closed arcs. -/
theorem peaks (h : Radial s r) (f : Later r.o a.o d)
    (ha : Controlled a C) (hd : 0 < δ) (hb : β < 1) :
    ∀ᶠ i in atTop, ∀ γ w, Particle.Geodesic a.o (view r d γ) w →
      ∀ x, 2*δ ≤ |sin (r.angle x)| → Tendsto (view r d γ) atTop (𝓝 (r.angle x)) →
      Peaks s r a i d γ x β (MotionPeak.peak a (view r d γ) i)
        (Summits.sample a (r.angle x) i) (Transits.hit a (view r d γ) false i) := by
  obtain ⟨η,hη,hη'⟩ := exists_between hb
  filter_upwards [MotionPeak.late ha 96 hd,uniform ha hd,Passage.uniformly a hd,
    MotionPeak.correspond ha hd hη',weaken a r.κ hη,span ha hd,MotionPeak.before ha hd,
    calibration h f ha hd hb,Transits.tail a (eventually_gt_atTop 0)]
    with i hs hh hn hc he hsp hu hr ht γ w hv x hx hg
  have hl : δ ≤ |sin (r.angle x)| := by linarith only [hx,hd]
  have hw := hh _ _ hv _ hx hg
  have hm := MotionPeak.fall hs hw hv
  have ha' := hsp _ _ hv hw
  have h₀ := hc _ _ hv hw _ hl hg
  let p := MotionPeak.peak a (view r d γ) i
  let n := Summits.sample a (r.angle x) i
  have hp : p ∈ arc a i := MotionPeak.inside ..
  have h₁ : Passage.Peak a i n (r.angle x) := by
    unfold n Summits.sample
    rw [if_pos (hn _ hl)]
    exact hn _ hl
  have ht₁ := (ht _ hp).le
  have ht₂ := (ht _ h₁.arc).le
  refine ⟨hp,h₁.arc,ha'.negative.1,?_,?_,?_,?_,?_⟩
  · exact r.order (f.zero.le.trans (add_nonneg ht₁ f.time))
      (f.zero.le.trans (add_nonneg (ht _ ha'.negative.1).le f.time))
      (add_lt_add_left (hu _ _ hv hw _ ha'.negative) _)
  · intro t hi
    exact ⟨(maximum h f (ht t hi) γ).trans (h₀.1 t hi).1,
      (maximum h f (ht t hi) (fun _ => x)).trans (h₀.1 t hi).2,
      order h f ha' hi⟩
  · intro t hi hy
    rw [length h f (ht _ hi).le,length h f ht₁]
    exact hm.strict hi hy
  · rw [clock f ht₁,clock f ht₂,add_sub_add_right_eq_sub]
    exact ⟨h₀.2.1,h₀.2.2.trans (by linarith only [he,exp_pos (-(η*a.T i))])⟩
  intro e ho
  have hs' := hr p (γ (date r d p)) _ hm.summit e ho
  exact ⟨hs'.1,hs'.2 x hl n h₁⟩

theorem directions (h : Radial s r) (hw : Optical.Travel r.o l) (f : Later r.o a.o d)
    (ha : Controlled a C) (hd : 0 < δ) (hb : β < 1) :
    ∀ᶠ i in atTop, ∀ μ q, 2*δ ≤ |sin (r.angle (limit s μ q))| →
      let γ := FreeFall.track s μ q
      let x := limit s μ q
      Peaks s r a i d γ x β (MotionPeak.peak a (view r d γ) i)
        (Summits.sample a (r.angle x) i) (Transits.hit a (view r d γ) false i) := by
  filter_upwards [peaks h f ha hd hb] with i hi μ q hx
  exact hi _ _ (geodesic h f μ q) _ hx (arrives h hw d μ q)

end
end Tidal.Tetrad
