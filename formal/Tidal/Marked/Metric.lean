import Tidal.Marked.Connection

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Marked
noncomputable section
open scoped NNReal

open Real Quadrature Reduced Regularity
open scoped ContDiff ENat
variable {P A K x t : ℝ} {b : Base} {g : World} {p : Weaver.Point}
abbrev Vector := Fin 3 → ℝ
variable {v w : Marked.Vector} {u : View} {H : View → ℝ}

def values (u : View) : Reduced.Vector := fun i => u.2 (.inl i)
def component (u : View) (i : Fin 2) := u.2 (.inr i)
def time (u : View) := u.1.1
def R (u : View) := exp (-time u)
def Y (u : View) := exp (height (values u))
def D (u : View) := exp ((six (values u) 1 + log 2)/2)
def N (K : ℝ) (u : View) := R u * D u / K * exp (-time u-height (values u)/2)
def width (K : ℝ) (u : View) := N K u / speed (values u)
def second (u : View) (v : Marked.Vector) := v 1+component u 1*v 2
def first (u : View) (v : Marked.Vector) := v 0+component u 0*v 2+shear (values u)*second u v

def spatial (K : ℝ) (v w : Marked.Vector) (u : View) :=
  Y u * first u v * first u w + R u^2 / Y u * second u v * second u w +
  width K u ^ 2 * v 2 * w 2

theorem lapse_pos (hK : 0 < K) (u : View) : 0 < N K u :=
  mul_pos (div_pos (mul_pos (exp_pos _) (exp_pos _)) hK) (exp_pos _)

theorem width_pos (hK : 0 < K) (u : View) : 0 < width K u :=
  div_pos (lapse_pos hK u) (exp_pos _)

theorem smooth_lapse (K : ℝ) : ContDiff ℝ ∞ (N K) := by
  unfold N R time D six height values
  fun_prop

theorem smooth_width (K : ℝ) : ContDiff ℝ ∞ (width K) := by
  apply (smooth_lapse K).div _ (fun u => (exp_pos _).ne')
  unfold six values
  fun_prop

theorem smooth_spatial (K : ℝ) (v w : Marked.Vector) : ContDiff ℝ ∞ (spatial K v w) := by
  have hw := smooth_width K
  unfold spatial Y first second component shear R time height values
  fun_prop (disch := intros; exact exp_ne_zero _)

theorem nonnegative (K : ℝ) (v : Marked.Vector) (u : View) :
    width K u ^ 2 * (v 2)^2 ≤ spatial K v v u := by
  have hy : 0 < Y u := exp_pos _
  unfold spatial
  rw [mul_assoc (Y u),mul_assoc (_/_),mul_assoc (_^2),← sq,← sq,← sq]
  exact le_add_of_nonneg_left (by positivity)

theorem positive (hK : 0 < K) (hv : v ≠ 0) (u : View) : 0 < spatial K v v u := by
  have hy : 0 < Y u := exp_pos _
  have hr : 0 < R u := exp_pos _
  have hw := width_pos hK u
  by_cases h₂ : v 2 = 0
  · unfold spatial
    simp only [first,second,h₂,mul_zero,add_zero,mul_assoc (Y u),mul_assoc (_/_),← sq]
    by_cases h₁ : v 1 = 0
    · have h₀ : v 0 ≠ 0 := fun h => hv (by funext i; fin_cases i <;> assumption)
      rw [h₁,mul_zero,add_zero]; positivity
    positivity
  exact (show 0 < width K u^2*(v 2)^2 by positivity).trans_le (nonnegative ..)

def horizontal (u : View) (a : ℝ) : Marked.Vector :=
  ![-component u 0*a,-component u 1*a,a]

theorem minimum (K : ℝ) (u : View) (a : ℝ) :
    spatial K (horizontal u a) (horizontal u a) u = width K u^2*a^2 := by
  simp [spatial,first,second,horizontal]
  ring

def here (A K : ℝ) (b : Base) (g : World) := view (fields A K b g)

theorem identities (hK : 0 < K) (A : ℝ) (b : Base) (g : World) (p : Weaver.Point) :
    let u := here A K b g p
    R u*width K u/N K u = g.density p ∧
    K*N K u*√(Y u)/R u^2 = exp (g.twist p) ∧
    N K u / width K u = AreaWave.a g.v p := by
  let u := here A K b g p
  have hN := lapse_pos hK u
  have ha : speed (values u) = AreaWave.a g.v p := rfl
  have hp := AreaWave.a_pos g.v p
  change R u*width K u/N K u = g.density p ∧
    K*N K u*√(Y u)/R u^2 = exp (g.twist p) ∧ N K u / width K u = AreaWave.a g.v p
  refine ⟨?_,?_,?_⟩
  · rw [width,ha,← g.light]
    change exp (-p.1)*_/_ = _
    have := g.pos p
    field_simp
  · have hs (x : ℝ) : √(exp x) = exp (x/2) := by
      rw [← exp_log (sqrt_pos.mpr (exp_pos x)),log_sqrt (exp_pos x).le,log_exp]
    rw [N,Y,hs,exp_sub]
    change K*(exp (-p.1)*exp (g.twist p)/K*(exp (-p.1)/exp (g.f p/2)))*
      exp (g.f p/2)/exp (-p.1)^2 = _
    field_simp
  rw [width,ha]
  field_simp

end
end Tidal.Marked
