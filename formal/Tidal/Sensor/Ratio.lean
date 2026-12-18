import Tidal.Sensor.Angle
import Tidal.Plateau.Spread

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical Matrix

namespace Sensor
open Tidal.Frame Spectral Sharp

variable {s : Scale ℕ} {a : ℕ → Train} {j : ℕ → ℕ} {C : ℝ}
  {t θ : ℕ → ℝ} {X : Core s.K} {h z : s.K} {μ ρ : ℕ → ℝ}
  {u v w U V W : ℕ → ℂ}

theorem lower {f : ℕ → ℝ} (h : Fast s ρ f) (hl : ∀ᶠ i in s.u, μ i ≤ ρ i) :
    Fast s μ f := by
  obtain ⟨d,hd,he⟩ := small_iff.mp h
  refine small_iff.mpr ⟨d,hd,?_⟩
  filter_upwards [he,hl] with i hi hh
  rw [abs_mul,abs_of_pos (exp_pos _)] at hi ⊢
  exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hh) (abs_nonneg _)).trans hi

/-- Sorting the noisy roots costs no separation of their radii.
We only need the true middle radius and the two wing errors. -/
theorem ratio (e : Epoch s a j C) (p : View s a j X t θ h z)
    (l : Modes s a j X t θ h z ρ u v w)
    (hs : ∀ᶠ i in s.u, ‖v i‖ ≤ ‖u i‖ ∧ ‖u i‖ ≤ ‖w i‖)
    (ha : ∀ᶠ i in s.u, s.height i ≤ μ i) (hl : ∀ᶠ i in s.u, μ i ≤ ρ i)
    (hu : Fast s μ (fun i => ‖U i‖^2-‖u i‖^2))
    (hv : Fast s μ (fun i => ‖V i‖^2-‖v i‖^2))
    (hw : Fast s μ (fun i => ‖W i‖^2-‖w i‖^2)) :
    Fast s μ (fun i => max ‖U i‖ ‖W i‖ / min ‖U i‖ ‖V i‖ - (start a j i).q) := by
  have h₀ : Fast s μ (fun _ => 0) := by simpa [Fast] using (Read.zero s)
  have h₁ := (Tilt.clip hu hw h₀ (hs.mono fun i hi =>
    sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hi.2 2))).1
  have h₂ := (Tilt.clip hv hu h₀ (hs.mono fun i hi =>
    sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hi.1 2))).2
  have hp : 0 < ns (side X.H X.P h z X.β) := ns_pos.mpr (mul_ne_zero (base_ne p.sweep)
    (p.sweep.circle (p.sweep.radius_eq p.unit)).base)
  have hn := l.low.right.normSq
  simp only [Complex.normSq_eq_norm_sq] at hn
  refine Tilt.recover_gap p.read_q (zero_lt_one.trans p.sweep.ordered) hn hp ha ?_ ?_
    (.of_forall fun _ => ⟨by positivity,by positivity⟩)
  · apply (h₁.add (lower l.high.norms hl)).congr
    filter_upwards [e.control,p.location] with i hc ht
    have hx : (start a j i).Valid := Finite.valid hc _
    rw [sub_add_sub_cancel,wing_ratio (r := atPoint a t θ i) hx
        (pose_valid (active ht) _)]
    rcases le_total ‖U i‖ ‖W i‖ with g|g
    · rw [max_eq_right g,max_eq_right (pow_le_pow_left₀ (norm_nonneg _) g 2)]
    rw [max_eq_left g,max_eq_left (pow_le_pow_left₀ (norm_nonneg _) g 2)]
  apply (h₂.add (lower l.low.norms hl)).congr
  filter_upwards with i
  rw [sub_add_sub_cancel]
  rcases le_total ‖U i‖ ‖V i‖ with g|g
  · rw [min_eq_left g,min_eq_right (pow_le_pow_left₀ (norm_nonneg _) g 2)]
  rw [min_eq_right g,min_eq_left (pow_le_pow_left₀ (norm_nonneg _) g 2)]

end Sensor

namespace Sensor
open Tidal.Frame Spectral Sharp
variable {s : Scale ℕ} {a : ℕ → Train} {j : ℕ → ℕ} {C : ℝ}
  {t θ : ℕ → ℝ} {X : Core s.K} {n D h z : s.K} {μ : ℕ → ℝ}
  {I J : ℕ → ℂ}

theorem stability (e : Epoch s a j C) (p : View s a j X t θ h z)
    (ht : ∀ᶠ i in s.u, Window (a i) (j i) (t i) C)
    (m : Sample s (atPoint a t θ) n X.H D X.P h z) (hz : z ≠ 0)
    (hp : ∀ᶠ i in s.u, 0 ≤ signal (atPoint a t θ i))
    (ha : ∀ᶠ i in s.u, s.height i ≤ μ i) (hl : ∀ᶠ i in s.u, μ i ≤ rate s a j t i)
    (hi : CFast s μ (fun i => I i-quad (data (atPoint a t θ i))))
    (hj : CFast s μ (fun i => J i-cubic (data (atPoint a t θ i)))) :
    (∀ᶠ i in s.u, I i ≠ 0 ∧ J i ≠ 0) ∧
    Fast s μ (fun i => Tilt.spread (Pencil.index (I i) (J i))-Shadow.q (a i).r (j i)) := by
  obtain ⟨ci,cj,_,_,pi⟩ := m.tide p.sweep (v := fun _ => 0) (.of_forall fun _ => by norm_num)
  have hv : 0 < ns (side X.H X.P h z X.β) := ns_pos.mpr (mul_ne_zero (base_ne p.sweep)
    (p.sweep.circle (p.sweep.radius_eq p.unit)).base)
  have hg := third_gap p.sweep p.unit
  have ri := Tilt.same hi ha ci
  have rj := Tilt.same hj ha cj
  have hn := (ri.nonzero pi).and (rj.nonzero (Tilt.product_ne hv hg))
  refine ⟨hn,?_⟩
  obtain ⟨u,v,w,l⟩ := approximate e p.toAnchor ht m hz
  have hh := (sorted p hz m hp l).mono fun _ h => And.intro h.lower h.upper
  obtain ⟨V,W,U,hs,hV,hW,hU⟩ := lift_split ri rj
  have hd := distinct p.sweep p.unit hz
  have hu := root hU hV hW l.mid.left hd hi hj (fun i => (hs i).cycle.cycle) l.split
  have hv' := root hV hW hU l.low.left hd.rotate.rotate hi hj hs (fun i => (l.split i).cycle)
  have hw := root hW hU hV l.high.left hd.rotate hi hj (fun i => (hs i).cycle)
    (fun i => (l.split i).cycle.cycle)
  have hr := ratio e p l hh ha hl hu.norms hv'.norms hw.norms
  apply (hr.add (lower (reciprocal e p.toAnchor t) hl)).congr
  filter_upwards [hn,read_lt hV hW hg] with i hi' hlo
  rw [Tilt.spread_eq (hs i).cycle.cycle hi'.1 hi'.2 hlo.le]
  exact sub_add_sub_cancel _ _ _

end Sensor

end
end Tidal.Letter
