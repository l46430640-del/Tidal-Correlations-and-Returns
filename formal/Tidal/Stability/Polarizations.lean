import Tidal.Stability.Metric

open Set Filter Topology Real
namespace Tidal.Stability
noncomputable section
open Domain Tidal.Frame
open scoped Classical ContDiff

/-! Recover wave variables and their angular derivatives from
the state and its first spatial jet. -/

abbrev Test := Basis (Levels (Fin 10))

def w (u : Sample) := (u.2 2 + u.2 3)/2
def u (x : Sample) := (x.2 4 + x.2 5)/2
def y (u : Sample) := (u.2 2 - u.2 3)/2
def z (u : Sample) := (u.2 4 - u.2 5)/2
def twist (u : Sample) := √(u.2 1)*u.2 0

variable {g : Weaver.Metric} {F : Sample → ℝ} {α : Weaver.Scalar}

def test (g : Weaver.Metric) := data (jet (0,1) (Weaver.plane g))

theorem decode (g : Weaver.Metric) (p : Point) :
    let b := data (Weaver.plane g) p
    let q := Weaver.radius p
    w b = g.w q ∧ u b = g.u q ∧ y b = g.y q ∧ z b = g.z q := by
  simp only [w,u,y,z,data,Weaver.plane,Function.comp_apply,Weaver.Metric.state,
    pack,Matrix.cons_val]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem twist_eq (h : Weaver.Cylinder g) (p : Point) :
    twist (data (Weaver.plane g) p) = g.D (Weaver.radius p) := by
  have hm := h.mpos (Weaver.radius_pos p)
  change √((g.D (Weaver.radius p) / g.m (Weaver.radius p))^2)*g.m (Weaver.radius p) = _
  rw [sqrt_sq (div_pos (g.Dpos (Weaver.radius_pos p)) hm).le,div_mul_cancel₀ _ hm.ne']

def scaled (F : Sample → ℝ) (v : Test) :=
  exp (-v.1)*(base v).2 0 * response (0,1) F v

theorem scaled_eq (h : Weaver.Cylinder g)
    (hf : ContDiff ℝ ∞ F)
    (he : ∀ p, F (data (Weaver.plane g) p) = α (Weaver.radius p))
    (p : Point) (ha : ContDiffAt ℝ ∞ α (Weaver.radius p)) :
    scaled F (test g p) = Weaver.X g α (Weaver.radius p) := by
  have hh := (hf.comp (smooth_data h.smooth)).differentiable (by simp) p
  have hx := (Weaver.angular hh).unique ((Weaver.angular (ha.differentiableAt (by simp))).congr_of_eventuallyEq
    (Eventually.of_forall (fun x => he (p.1,x))))
  rw [scaled,test,← derivative_eq (solve h) _ _ hf.contDiffAt]
  exact congrArg (fun a => exp (-p.1)*g.m (Weaver.radius p)*a) hx

theorem smooth_scaled (hf : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (scaled F) := by
  have hr : ContDiff ℝ ∞ (rate (ι := Fin 10) 2 0) :=
    contDiff_const.prodMk ((smooth_layer _).comp contDiff_snd)
  have hd : ContDiff ℝ ∞ (response (0,1) F) :=
    ((hf.fderiv_right (by simp)).comp smooth_base).clm_apply hr
  unfold scaled base layer
  fun_prop

end
end Tidal.Stability
