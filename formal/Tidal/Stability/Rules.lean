import Tidal.Stability.Diagonal

open Set Filter Topology Real
namespace Tidal.Stability
noncomputable section
open Domain
open scoped Classical ContDiff

/-! Commutation and the chain rule for directional jets. -/

variable {ι : Type} [Fintype ι] {A P : ℝ} {E : System ι}
  {f g : Point → Vec ι} {F : Basis ι → Vec ι}

theorem derivative (h : ContDiff ℝ ∞ f) (v p : Point) : D v f p = fderiv ℝ f p v := by
  rw [fderiv_pi (φ := fun i q => f q i) (fun i =>
    (contDiff_pi.mp h i).differentiable (by simp) p)]
  rfl

theorem smooth_data (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (data f) := contDiff_fst.prodMk h

theorem chain (hf : ContDiff ℝ ∞ f) (hF : ContDiff ℝ ∞ F) (v p : Point) :
    D v (F ∘ data f) p = fderiv ℝ F (data f p) (v.1,D v f p) := by
  rw [derivative (hF.comp (smooth_data hf)),derivative hf,fderiv_comp _ (hF.differentiable
    (by simp) _) ((smooth_data hf).differentiable (by simp) p),ContinuousLinearMap.comp_apply]
  unfold data
  rw [(hasFDerivAt_fst.prodMk (hf.differentiable (by simp) p).hasFDerivAt).fderiv]
  rfl

theorem dmul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v p : Point) :
    D v (f*g) p = D v f p*g p + f p*D v g p := by
  funext i
  simp only [D,Pi.mul_apply,Pi.add_apply,Weaver.diff]
  rw [fderiv_fun_mul ((contDiff_pi.mp hf i).differentiable (by simp) p)
    ((contDiff_pi.mp hg i).differentiable (by simp) p)]
  simp [mul_comm,add_comm]

theorem dsub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v p : Point) :
    D v (f-g) p = D v f p-D v g p := by
  rw [derivative (f := f-g) (hf.sub hg),derivative hf,derivative hg,
    fderiv_sub (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl

theorem commute (hf : ContDiff ℝ ∞ f) (v w p : Point) :
    D v (D w f) p = D w (D v f) p :=
  funext fun i => Weaver.mixed (contDiff_pi.mp hf i).contDiffAt v w

theorem periodic (hf : Sol E P f) (v : Point) (t : ℝ) :
    Function.Periodic (fun y => D v f (t,y)) P := by
  intro x
  funext i
  have h (y : ℝ) : HasDerivAt (fun s => f (t+s*v.1,y+s*v.2) i) (D v f (t,y) i) 0 := by
    have hd : HasDerivAt (fun s : ℝ => (t+s*v.1,y+s*v.2)) v 0 := by
      simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const v.1).const_add t).prodMk
        (((hasDerivAt_id' (0:ℝ)).mul_const v.2).const_add y)
    exact Weaver.along ((contDiff_pi.mp hf.smooth i).differentiable (by simp) (t,y)) hd (by simp)
  apply (h (x+P)).unique
  apply (h x).congr_of_eventuallyEq
  filter_upwards with s
  rw [add_right_comm x P]
  exact congrFun (hf.period _ _) i

theorem differentiated (hf : Sol E P f) (v p : Point) :
    T (D v f) p = fderiv ℝ E.F (data f p) (v.1,D v f p) -
      fderiv ℝ E.V (data f p) (v.1,D v f p)*X f p - E.V (data f p)*X (D v f) p := by
  have h : T f = E.F ∘ data f - (E.V ∘ data f)*X f := funext hf.flow
  have hh := E.velocity.comp (smooth_data hf.smooth)
  have hx := smooth_D hf.smooth (0,1)
  change D (1,0) (D _ _) _ = _
  rw [commute hf.smooth]
  change D v (T f) p = _
  rw [h,dsub (g := (E.V ∘ data f)*X f) (E.force.comp (smooth_data hf.smooth)) (hh.mul hx),
    dmul (g := X f) hh hx,chain hf.smooth E.force,chain hf.smooth E.velocity]
  unfold X
  rw [commute hf.smooth v (0,1)]
  simp only [Function.comp_apply]
  abel

end
end Tidal.Stability
