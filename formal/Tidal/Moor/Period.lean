import Tidal.Moor.Ready

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Moor
noncomputable section
open scoped NNReal

open Real Weighted Collar Amplify AreaWave Evolve
open scoped ContDiff ENat
variable {a b x y z t s P A κ θ B C w h δ ν c r ε q : ℝ} {o : Turn.Orbit}
  {k m : ℕ} {p d : Piece} {f g : Row} {v u : Sheet} {K J : Set ℝ}

def shift (P : ℝ) (i : Fin 6) := if i = 0 then log P else 0
def resize (P : ℝ) (f : Row) (x : ℝ) (i : Fin 6) := f (P*x) i-shift P i

theorem invert (hp : 0 < P) (f : Row) : resize P⁻¹ (resize P f) = f := by
  funext x i
  simp [resize,shift,mul_inv_cancel_left₀ hp.ne']
  split <;> ring

theorem lift_period (hf : Function.Periodic f P) :
    Function.Periodic (resize P f) 1 := by
  intro x; funext i
  simp only [resize,mul_add,mul_one,hf (P*x)]

theorem lift_smooth (P : ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (resize P f) := by
  apply contDiff_pi.mpr
  intro i
  exact ((contDiff_pi.mp hf i).comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => P*x))).sub
    contDiff_const

theorem lift_energy (P : ℝ) (f : Row) (x : ℝ) :
    energy (resize P f) x = energy f (P*x) := by simp [energy,W,Y,M,N,resize,shift]

theorem lift_a (hp : 0 < P) (f : Row) (x : ℝ) : exp (resize P f x 0) = exp (f (P*x) 0)/P := by
  rw [resize,shift,if_pos rfl,exp_sub,exp_log hp]

theorem lift_x (P : ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) (i : Fin 6) :
    deriv (col (resize P f) i) x = deriv (col f i) (P*x)*P := by
  have hd : DifferentiableAt ℝ (col f i) (P*x) :=
    (contDiff_pi.mp hf i).differentiable (by simp) _
  have ha : HasDerivAt (fun y => P*y) P x := by simpa using (hasDerivAt_id' x).const_mul P
  exact ((hd.hasDerivAt.comp x ha).sub_const (shift P i)).deriv

theorem lift_balance (hp : 0 < P) (hf : ContDiff ℝ ∞ f) (h : balance f) :
    balance (resize P f) := by
  intro x
  have he : current (resize P f) x = current f (P*x) := by simp [current,W,Y,M,N,resize,shift]
  rw [he,lift_a hp,lift_x _ hf,div_mul_eq_mul_div,← mul_assoc,mul_div_cancel_right₀ _ hp.ne']
  exact h _

theorem lift_rhs (hp : 0 < P) (hf : ContDiff ℝ ∞ f) (x : ℝ) (i : Fin 6) :
    rhs (resize P f) i x = rhs f i (P*x) := by
  have he : vel (resize P f) i x = vel f i (P*x)/P := by
    simp only [vel,speeds,lift_a hp]
    fin_cases i <;> simp [neg_div]
  have hg : src (resize P f) i x = src f i (P*x) := by simp [src,force,resize,shift]
  rw [rhs,he,hg,lift_x _ hf,div_mul_eq_mul_div,← mul_assoc,mul_div_cancel_right₀ _ hp.ne']
  rfl

theorem Ready.one (h : Ready P f) : Ready 1 (resize P f) := by
  obtain ⟨x,hx⟩ := h.active
  refine ⟨one_pos,lift_smooth _ h.smooth,lift_period h.repeats,
    lift_balance h.period h.smooth h.balanced,x/P,?_⟩
  rwa [lift_energy,mul_div_cancel₀ _ h.period.ne']

end
end Tidal.Moor
