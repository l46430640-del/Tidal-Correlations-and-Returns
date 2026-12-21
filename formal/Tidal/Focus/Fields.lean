import Tidal.Focus.Curve

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical


open Weaver
structure Field where
  fn : Scalar
  smooth : ContDiff ℝ ∞ fn

namespace Field
instance : CoeFun Field (fun _ => Scalar) := ⟨fn⟩

variable {a b c d k z P t u₀ v₀ : ℝ} {x y r p q u v f g : V}
variable {F G : Field} {X : ℝ → V}

def part (F : Field) (e : Point) : Field :=
  ⟨diff e F,(F.smooth.fderiv_right (by simp)).clm_apply contDiff_const⟩
def dt (F : Field) := F.part (1,0)
def dx (F : Field) := F.part (0,1)

def onPath (F : Field) (x : V) : V :=
  ⟨fun t => F (t,x t),F.smooth.continuous.comp (continuous_subtype_val.prodMk x.continuous)⟩

@[simp] theorem apply (F : Field) (x : V) (t : I) : F.onPath x t = F (t,x t) := rfl

theorem path_eq (F : Field) : F.onPath = transform date F := by
  funext x
  exact ContinuousMap.ext fun t => (transform_apply (F.smooth.continuous.continuousOn
    (s := univ)) (p := date) (X := x) (fun _ => mem_univ _) t).symm

theorem smooth_path (F : Field) : ContDiff ℝ ∞ F.onPath := by
  rw [F.path_eq]
  exact contDiff_iff_contDiffAt.mpr fun x => transform_smooth isOpen_univ
    F.smooth.contDiffOn (fun _ => mem_univ _)

theorem change (F : Field) (h : HasDerivAt X y t) :
    HasDerivAt (fun a => F.onPath (X a)) (F.dx.onPath (X t)*y) t := by
  have hs : Safe date univ (X t) := fun _ => mem_univ _
  have hd := (transform_deriv isOpen_univ F.smooth.contDiffOn hs).comp_hasDerivAt t h
  rw [F.path_eq]
  apply hd.congr_deriv
  ext i
  rw [operator_apply,linearize_apply isOpen_univ F.smooth.contDiffOn hs]
  change fderiv ℝ F (date i,X t i) (0,y i) = fderiv ℝ F (date i,X t i) (0,1)*y i
  rw [show ((0,y i) : Point) = y i • ((0,1) : Point) by simp,map_smul,smul_eq_mul,mul_comm]

theorem along (F : Field) (h : Rate x y) :
    Rate (F.onPath x) (F.dt.onPath x+F.dx.onPath x*y) := by
  apply rate
  intro i hi
  apply (motion (F.smooth.differentiable (by simp) (i,x i)) (clock.at_time i hi)
    (h.at_time i hi) (by rw [Volterra.extend_eq,Volterra.extend_eq]; rfl)).congr_deriv
  simp only [ContinuousMap.one_apply,one_mul,ContinuousMap.add_apply,ContinuousMap.mul_apply]
  rw [mul_comm (y i)]
  rfl
end Field

end
end Tidal.Focus
