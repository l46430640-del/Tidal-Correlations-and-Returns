import Tidal.AreaWave.Balance

open Set Filter Topology Real
namespace Tidal.AreaWave
noncomputable section
open scoped Classical ContDiff
open Weaver

/-! A periodic field may be integrated along a time line while
retaining joint smoothness in time and angle. -/

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def integrate (g : Point × ℝ → Y) (p : Point) := ∫ t in (0:ℝ)..1, g (p,t)

def vary (g : Point × ℝ → Y) (w : Point × ℝ) : Point →L[ℝ] Y :=
  (fderiv ℝ g w).comp (ContinuousLinearMap.inl ℝ Point ℝ)

theorem vary_smooth {g : Point × ℝ → Y} (h : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (vary g) :=
  (h.fderiv_right (by simp)).clm_comp contDiff_const

theorem compact_deriv {g : Point × ℝ → Y} (h : ContDiff ℝ ∞ g) (p : Point) :
    HasFDerivAt (integrate g) (integrate (vary g) p) p := by
  have hh (p : Point) : Continuous (fun t => g (p,t)) :=
    h.continuous.comp (continuous_const.prodMk continuous_id)
  have hh' : Continuous (fun t => vary g (p,t)) :=
    (vary_smooth h).continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M,hM⟩ := ((isCompact_closedBall p 1).prod (isCompact_uIcc (a := 0) (b := 1)))
    |>.exists_bound_of_continuousOn (vary_smooth h).continuous.continuousOn
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => g (y,t)) (F' := fun y t => vary g (y,t)) (bound := fun _ => M)
    (Metric.closedBall_mem_nhds p one_pos) (Eventually.of_forall fun x => (hh x).aestronglyMeasurable)
    ((hh p).intervalIntegrable ..) hh'.aestronglyMeasurable _ intervalIntegrable_const
  · exact Eventually.of_forall fun t _ x _ =>
      ((h.differentiable (by simp) (x,t)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t))
  exact Eventually.of_forall fun t ht x hx => hM (x,t) ⟨hx,uIoc_subset_uIcc ht⟩

theorem compact_smooth {g : Point × ℝ → Y} (h : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (integrate g) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing Y with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun p => (compact_deriv h p).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    exact ⟨_,ih (vary_smooth h),compact_deriv h⟩

end

def primitive (f : ℝ → ℝ) (g : Scalar) (p : Point) :=
  f p.2 + ∫ t in (0:ℝ)..p.1, g (t,p.2)

theorem primitive_zero (f : ℝ → ℝ) (g : Scalar) (x : ℝ) : primitive f g (0,x) = f x := by
  simp [primitive]

theorem primitive_period {f : ℝ → ℝ} {g : Scalar} (hf : Function.Periodic f 1)
    (hg : ∀ p : Point, g (p.1,p.2+1) = g p) (p : Point) :
    primitive f g (p.1,p.2+1) = primitive f g p := by
  have hh (t : ℝ) := hg (t,p.2)
  simp only [primitive,hf _,hh]

theorem primitive_smooth {f : ℝ → ℝ} {g : Point → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (primitive f g) := by
  let r (w : Point × ℝ) := (w.1.1*w.2,w.1.2)
  have he : primitive f g = fun p => f p.2+p.1*integrate (g ∘ r) p := by
    funext p
    unfold primitive integrate r
    simp only [Function.comp_apply]
    rw [intervalIntegral.mul_integral_comp_mul_left (f := fun t => g (t,p.2)),mul_zero,mul_one]
  rw [he]
  exact (hf.comp contDiff_snd).add
    (contDiff_fst.mul (compact_smooth (hg.comp (by unfold r; fun_prop))))

theorem primitive_T (f : ℝ → ℝ) {g : Scalar} (hg : Continuous g) (p : Point) :
    Along p T (primitive f g) (g p) := by
  have hc : Continuous (fun t => g (t,p.2)) := hg.comp (continuous_id.prodMk continuous_const)
  have hh : HasDerivAt (fun r => ∫ t in (0:ℝ)..r, g (t,p.2)) (g p) p.1 :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have ht := (hasDerivAt_id' (0:ℝ)).const_add p.1
  have he : HasDerivAt (fun r => ∫ t in (0:ℝ)..r, g (t,p.2)) (g p) (p.1+0) := by simpa
  simpa [Along,line,T,primitive,Function.comp_def] using!
    ((he.comp 0 ht).const_add (f p.2))

end
end Tidal.AreaWave
