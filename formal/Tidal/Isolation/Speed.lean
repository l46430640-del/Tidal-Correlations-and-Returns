import Tidal.Isolation.Critical
import Tidal.MotionPeak.Speed
import Tidal.MotionPeak.Jacobi
import Tidal.Passage.Recurrence

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Isolation
noncomputable section
open scoped NNReal

open scoped Classical ContDiff
open Volterra
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Real Turn Turn.State Tidal.Frame Particle Tides
variable {o : Orbit} {γ : ℝ → ℝ} {u : ℝ → Velocity} {t : ℝ}

open MotionPeak

theorem fast_zero (o : Orbit) :
    ∃ᶠ t in atTop, o.a ≤ t ∧ o.s t = 0 ∧ 2*o.R t < |o.p t| := by
  obtain ⟨a,rfl⟩ := Passage.arrangement o
  apply (Orbit.sequence_atTop a.chain).frequently
  apply Eventually.frequently
  filter_upwards [(a.o.amplitude.comp (Orbit.sequence_atTop a.chain)).eventually
    (eventually_gt_atTop 4)] with i hi
  refine ⟨a.starts i,(a.chain i).left,?_⟩
  change 4 < a.o.amp (a.z i) at hi
  rw [a.o.amp_eq (a.starts i),(a.chain i).left] at hi
  have hr := a.o.rpos (a.starts i)
  simp only [Real.sinh_zero,zero_pow (by decide : 2 ≠ 0),add_zero,div_pow,
    lt_div_iff₀ (sq_pos_of_pos hr)] at hi
  exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) (by rw [sq_abs]; nlinarith only [hi])

theorem bending {r : Polar} {v d : ℝ} (hv : |v| ≤ 1)
    (hj : r.J = 0) (hc : 0 < r.C) (hp : 2*r.C < |r.P|) (ha : r.h^2+r.ζ^2 = 1)
    (hs : MotionPeak.signal r v = 0) : 0 < MotionPeak.slope r v d := by
  have he := lt_trans (by positivity : 0 < 2*r.C) hp
  have hh : r.h = 0 := by
    simpa [MotionPeak.signal,hj,(abs_pos.mp he)] using hs
  have hz : r.ζ^2 = 1 := by simpa [hh] using ha
  have hu : |r.ζ| = 1 := by nlinarith only [sq_abs r.ζ,hz,abs_nonneg r.ζ]
  have hb : |r.P*r.ζ*v| ≤ |r.P| := by
    rw [abs_mul,abs_mul,hu,mul_one]
    exact mul_le_of_le_one_right he.le hv
  have hl := mul_lt_mul_of_pos_right hp he
  rw [← sq,sq_abs] at hl
  unfold MotionPeak.slope Polar.bend
  rw [hj]
  nlinarith only [mul_le_mul_of_nonneg_right (abs_le.mp hb).1 hc.le,
    hl,congrArg (fun x => r.P^2*x) hz]

structure Causal (o : Orbit) (γ : ℝ → ℝ) : Prop where
  zero : o.a = 0
  analytic : ContDiffOn ℝ ω γ (Ici 0)
  speed : ∀ t > 0, |deriv γ t| ≤ o.R t

theorem moving (h : Geodesic o γ u) : Causal o γ := by
  refine ⟨h.zero,angle h,fun t ht => ?_⟩
  rw [(h.angle _ ht.le).deriv,abs_mul,abs_of_pos (o.rpos (h.zero.le.trans ht.le))]
  exact mul_le_of_le_one_right (o.rpos (h.zero.le.trans ht.le)).le (slow h ht.le)

theorem normal (h : o.a = 0) (x : ℝ) : Causal o (fun _ => x) := by
  refine ⟨h,contDiffOn_const,fun t ht => ?_⟩
  simpa using (o.rpos (h.le.trans ht.le)).le

theorem changes (h : Causal o γ) : ∃ t > 0, ¬IsLocalMax (MotionPeak.length o γ) t := by
  by_contra! he
  obtain ⟨t,⟨ht,hs,hp⟩,ht'⟩ := ((fast_zero o).and_eventually (eventually_gt_atTop 0)).exists
  let w := fun v => deriv γ v/o.R v
  have ha (v) (hv : 0 < v) := (h.analytic.contDiffAt (Ici_mem_nhds hv)).analyticAt
  have hv (v) (hx : 0 < v) : HasDerivAt γ (o.R v*w v) v := by
    rw [show o.R v*w v = deriv γ v from
      mul_div_cancel₀ _ (o.rpos (h.zero.le.trans hx.le)).ne']
    exact (ha v hx).differentiableAt.hasDerivAt
  have hz (v : ℝ) (hx : 0 < v) : reading o γ w v = 0 :=
    MotionPeak.stationary (h.zero.le.trans hx.le) (hv _ hx) (he _ hx)
  have hd := (ha t ht').deriv.differentiableAt.hasDerivAt.div
    (o.flow t ht).hR (o.rpos ht).ne'
  have hh := MotionPeak.second ht (hv t ht') hd
  have hj : (pose o t (γ t)).J = 0 := by simp [pose,Orbit.j,hs]
  have hc : (pose o t (γ t)).C = o.R t := by simp [pose,hs]
  have hw : |w t| ≤ 1 := by
    unfold w
    rw [abs_div,abs_of_pos (o.rpos ht),
      div_le_one (o.rpos ht)]
    exact h.speed t ht'
  have hz' := hh.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    ((eventually_gt_nhds ht').mono hz))
  exact (bending hw hj (hc.symm ▸ o.rpos ht) (by rwa [hc])
    (pose_valid ht _).2.2 (hz t ht')).ne' hz'

theorem Causal.extremes (h : Causal o γ) (T : ℝ) :
    {t ∈ Icc 0 T | IsLocalExtr (MotionPeak.length o γ) t}.Finite :=
  stationary (length h.zero h.analytic) (changes h) T

theorem extremes (h : Geodesic o γ u) (T : ℝ) :
    {t ∈ Icc 0 T | IsLocalExtr (MotionPeak.length o γ) t}.Finite ∧
    {t ∈ Icc 0 T | IsLocalExtr (separation o γ u) t}.Finite := by
  have hf := (moving h).extremes T
  refine ⟨hf,(hf.insert 0).subset ?_⟩
  intro t ht
  rcases ht.1.1.eq_or_lt with he|hp
  · exact .inl he.symm
  exact .inr ⟨ht.1,ht.2.imp (minima h hp).mp (maxima h hp).mp⟩

theorem Causal.level (h : Causal o γ) (T k : ℝ) :
    {t ∈ Icc 0 T | MotionPeak.length o γ t = k}.Finite := by
  have he : ∃ t ≥ 0, MotionPeak.length o γ t-k ≠ 0 := by
    by_contra! hh
    obtain ⟨t,ht,hp⟩ := changes h
    apply hp
    filter_upwards [Ici_mem_nhds ht] with s hs
    exact ((sub_eq_zero.mp (hh s hs)).trans (sub_eq_zero.mp (hh t ht.le)).symm).le
  exact (finite (x := fun t => MotionPeak.length o γ t-k)
    ((length h.zero h.analytic).sub contDiffOn_const) he T).subset
      fun _ hh => ⟨hh.1,sub_eq_zero.mpr hh.2⟩

end
end Tidal.Isolation
