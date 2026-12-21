import Tidal.Pilot.Bound
import Tidal.Return.Continuation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Pilot
noncomputable section
open scoped NNReal

open Real Weaver Quadrature
open scoped ContDiff ENat
variable {A B P t s x ρ r C κ c θ : ℝ} {p : Point} {g : World} {F G : Scalar}
variable {m : Charge}
variable {h : Form} {p₀ : Plane} {γ : ℝ → Plane} {f : ℝ → ℝ} {u v b : ℝ}
namespace Form
abbrev Phase := ℝ × Plane
def field (h : Form) (p : Phase) := ((1:ℝ),h.drive p.1 p.2)
variable {y z : Phase} {α β : ℝ → Phase}

theorem time (hf : ODE.Arc h.field y b α) (ht : t ∈ Icc 0 b) :
    (α t).1 = y.1+t := by
  have ha : ODE.Arc (fun _ => (1:ℝ)) y.1 b (fun s => (α s).1) :=
    ⟨congrArg Prod.fst hf.init,fun s hs =>
      (ContinuousLinearMap.fst ℝ ℝ Plane).hasFDerivAt.comp_hasDerivAt s (hf.trace s hs)⟩
  have hg : ODE.Arc (fun _ => (1:ℝ)) y.1 b (fun s => y.1+s) :=
    ⟨add_zero _,fun s _ => (hasDerivAt_id' s).const_add _⟩
  exact ha.unique hg contDiff_const ht

theorem law (hf : ODE.Arc h.field y b α) (ht : t ∈ Icc 0 b) :
    HasDerivAt (fun s => (α s).2) (h.drive (y.1+t) (α t).2) t := by
  rw [← time hf ht]
  exact (ContinuousLinearMap.snd ℝ ℝ Plane).hasFDerivAt.comp_hasDerivAt t (hf.trace t ht)

theorem smooth (hv : Valid P h) {k : ℕ∞} : ContDiff ℝ k h.field :=
  contDiff_const.prodMk ((smooth_flow hv).of_le (WithTop.coe_le_coe.mpr le_top))

theorem confined (hv : Valid P h) (hp : 0 < P) (y : Phase) : ODE.Confined h.field y := by
  intro B hb
  obtain ⟨M,hM,he⟩ := uniform hv hp y.1 (y.1+B)
  let C := |y.2 0|+M*B
  let D := (1+|y.2 1|^2)*exp (3*M*B)
  refine ⟨Icc y.1 (y.1+B) ×ˢ closedBall (0 : Plane) (max C D),
    isCompact_Icc.prod (isCompact_closedBall ..),?_⟩
  intro b ht α hf
  have hs (s : ℝ) (hu : s ∈ Icc 0 b) : y.1+s ∈ Icc y.1 (y.1+B) :=
    ⟨le_add_of_nonneg_right hu.1,add_le_add_right (hu.2.trans ht.2) _⟩
  refine ⟨by rw [time hf (right_mem_Icc.mpr ht.1)]; exact hs _ (right_mem_Icc.mpr ht.1),?_⟩
  have hD : 0 ≤ D := by unfold D; positivity
  rw [mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (hD.trans (le_max_right _ _))).mpr
  intro i
  rw [norm_eq_abs]
  fin_cases i
  · have hd (s : ℝ) (hu : s ∈ Icc 0 b) :
        HasDerivAt (fun v => (α v).2 0) (h.angle (y.1+s,(α s).2 0) ((α s).2 1)) s :=
      hasDerivAt_pi.mp (law hf hu) 0
    have hx (s : ℝ) (hu : s ∈ Icc 0 b) :
        ‖deriv (fun v => (α v).2 0) s‖ ≤ M := by
      rw [(hd s hu).deriv,norm_eq_abs]
      exact (travel (hv.positive _) (hv.causal _) _).le.trans (he _ (hs s hu) _).1
    have hw := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun s hu => (hd s hu).differentiableAt) hx (convex_Icc ..)
      (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    rw [hf.init,sub_zero,norm_of_nonneg ht.1,norm_eq_abs] at hw
    apply le_trans _ (le_max_left ..)
    have ha := abs_add_le (y.2 0) ((α b).2 0-y.2 0)
    rw [add_sub_cancel] at ha
    exact ha.trans (add_le_add_right (hw.trans (mul_le_mul_of_nonneg_left ht.2 hM)) _)
  · have hh := Turn.deriv_compare (f := fun s => gauge ((α s).2 1))
      (g := fun s => 3*M*s) ht.1 (fun s hu => by
        have hd : HasDerivAt (fun v => (α v).2 1)
            (h.force (y.1+s,(α s).2 0) ((α s).2 1)) s := hasDerivAt_pi.mp (law hf hu) 1
        obtain ⟨w,hw,hw'⟩ := dgauge hd hM ((he _ (hs s hu) _).2 _)
        exact ⟨w,_,hw,(hasDerivAt_id' _).const_mul _,by rw [mul_one]; exact (le_abs_self _).trans hw'⟩)
    rw [hf.init,mul_zero,sub_zero] at hh
    exact (gauge_bound (hh.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))) le_rfl).trans
      (le_max_right C D)

end Form

end
end Tidal.Pilot
