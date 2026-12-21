import Tidal.Amplify.Residual
import Tidal.Barrier.Order

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Evolve
noncomputable section
open scoped NNReal

open Weighted Real AreaWave Weaver Amplify
open scoped ContDiff ENat
variable {f g : Scalar} {u v : Sheet} {ρ : ℝ → ℝ}
  {P w s x t C U Z J K κ E : ℝ} {k j m : ℕ} {o : Turn.Orbit}

def cut (f : Scalar) (s x : ℝ) := f (s,x)
def part (j : ℕ) (f : Scalar) (p : Point) := iteratedDeriv j (cut f p.1) p.2

theorem cut_smooth (h : ContDiff ℝ ∞ f) (s : ℝ) : ContDiff ℝ ∞ (cut f s) :=
  h.comp (contDiff_const.prodMk contDiff_id)

theorem diff_smooth (h : ContDiff ℝ ∞ f) (v : Point) : ContDiff ℝ ∞ (diff v f) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem slope (h : ContDiff ℝ ∞ f) (s : ℝ) :
    deriv (cut f s) = cut (ang f) s :=
  funext fun x => (angular (h.differentiable (by simp) (s,x))).deriv

theorem next (h : ContDiff ℝ ∞ f) (j : ℕ) :
    part (j+1) f = part j (ang f) := by
  funext p
  rw [part,iteratedDeriv_succ',slope h]; rfl

@[simp] theorem part_zero (f : Scalar) : part 0 f = f := by
  funext p; simp [part,cut]

theorem part_smooth (h : ContDiff ℝ ∞ f) (j : ℕ) : ContDiff ℝ ∞ (part j f) := by
  induction j generalizing f with
  | zero => rwa [part_zero]
  | succ j ih => rw [next h]; exact ih (diff_smooth h _)

theorem commute (h : ContDiff ℝ ∞ f) (v : Point) (j : ℕ) :
    diff v (part j f) = part j (diff v f) := by
  induction j generalizing f with
  | zero => rw [part_zero,part_zero]
  | succ j ih =>
    rw [next h,next (diff_smooth h _),ih (diff_smooth h _)]
    exact congrArg (part j) (funext fun _ => mixed h.contDiffAt _ _)

theorem tangent (h : ContDiff ℝ ∞ f) (s x r b w : ℝ) (j : ℕ) :
    ∃ c : ℝ → ℝ, c s = x ∧
    HasDerivAt (fun t => jet w j (cut f t) (c t))
      (jet w j (fun y => rad f (s,y)+r*b*ang f (s,y)) x) s := by
  let c (t : ℝ) := x+(t-s)*(r*b)
  have hc : c s = x := by simp [c]
  have hd : HasDerivAt c (r*b) s := by
    simpa only [one_mul] using! ((((hasDerivAt_id' s).sub_const s).mul_const (r*b)).const_add x)
  have hm := motion ((part_smooth h j).differentiable (by simp) (s,x))
    (hasDerivAt_id' s) hd (by simp [hc])
  refine ⟨c,hc,(hm.const_mul (w^j)).congr_deriv ?_⟩
  unfold rad ang
  rw [commute h,commute h,one_mul]
  have he := (cut_smooth (diff_smooth h (0,1)) s)
  change _ = jet w j (cut (rad f) s + (fun y => r*b*cut (ang f) s y)) x
  rw [jet_add (cut_smooth (diff_smooth h _) s).contDiffAt
    (contDiffAt_const.mul he.contDiffAt)]
  simp only [part,jet,iteratedDeriv_const_mul_field,mul_add,mul_assoc]

end
end Tidal.Evolve
