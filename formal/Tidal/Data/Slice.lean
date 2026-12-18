import Tidal.Data.Profile

open Set Filter Topology Real
namespace Tidal.Data
noncomputable section
open Turn Tidal.Frame
open scoped Classical ContDiff

/-! Smooth periodic Cauchy data in the common coframe, with
unchanged twist, metric, and first expansion component. -/

open Flux Selection Axis

def area (u : Base) := exp (-(u 0))
def twist (u : Base) := √(exp (u 2))
def width (u : Base) := area u*twist u
def ell (u : Base) := area u*width u
def Q (u : Base) (c x : ℝ) := c-u 1*cos x
def P (u : Base) (x : ℝ) := u 1*cos x
def F (u : Base) (x : ℝ) := u 1*sin x

def basis (u : Base) (c x : ℝ) (d : Frame.Vector) : Axis → ℝ
  | O => ell u*d.o
  | X => d.x+Q u c x*d.y
  | Y => area u*d.y
  | B => width u*d.b

def start (u : Base) (l r ε x : ℝ) : Rates :=
  let n := density l r ε x
  let V := cross (area u) (u 1) l r ε x
  ⟨n,P u x/2,V/2,0,F u x/2,twist u/2,n+((u 1)^2+twist u^2+V^2)/(4*n),
    -area u*deriv (density l r ε) x/n⟩

/-- Entries of the true spatial derivative, in a constant spatial
unit ell. In particular there is no time derivative in this jet. -/
def spatial (u : Base) (l r ε x : ℝ) : Rates :=
  let D := fun f : Rates → ℝ => area u*deriv (fun y => f (start u l r ε y)) x
  ⟨D Rates.n,D Rates.w,D Rates.v,D Rates.g,D Rates.z,D Rates.p,D Rates.H,D Rates.a⟩

def k (u : Base) (l r ε x : ℝ) (i j : Fin 3) :=
  -gamma (start u l r ε x) (space i) O (space j)/ell u

def doubled (u : Base) (l r ε x : ℝ) : Sym ℝ :=
  let n := density l r ε x
  let V := cross (area u) (u 1) l r ε x
  ⟨-P u x,-V,0,2*n+P u x,-twist u,P u x+((u 1)^2+twist u^2+V^2)/(2*n)⟩

variable {u : Base} {l r ε x : ℝ}

theorem area_pos (u : Base) : 0 < area u := exp_pos _
theorem twist_pos (u : Base) : 0 < twist u := sqrt_pos.mpr (exp_pos _)
theorem width_pos (u : Base) : 0 < width u := mul_pos (area_pos u) (twist_pos u)
theorem ell_pos (u : Base) : 0 < ell u := mul_pos (area_pos u) (width_pos u)

theorem nonzero {C σ : ℝ} (hl : l ∈ selected C σ u) : u 1 ≠ 0 := by
  have h : Active (datum u l) := active hl.1.1 (by rw [datum_eq]; rfl)
  intro hp
  simp [Active,datum_eq,State.j,hp] at h

theorem gradQ (u : Base) (c x : ℝ) : HasDerivAt (Q u c) (F u x) x := by
  convert! (((hasDerivAt_id' x).cos).const_mul (u 1)).const_sub c using 1
  unfold F
  ring

theorem polar (u : Base) (x : ℝ) : P u x ^ 2 + F u x ^ 2 = u 1 ^ 2 := by
  unfold P F
  linear_combination (u 1)^2*sin_sq_add_cos_sq x

theorem constraints (hp : u 1 ≠ 0) (hr : 0 < r) (l ε x : ℝ) :
    Constraints (start u l r ε x) (spatial u l r ε x) := by
  have hn := density_pos l r ε x
  have he := product hr hp (area u) l ε x
  change F u x*_ = _ at he
  constructor
  · simp only [start]
    field_simp
    linarith only [polar u x]
  · simp only [start]
    field_simp
    linarith only [he]
  · change area u*deriv (density l r ε) x = _
    simp only [start]
    field_simp
  · simp [spatial,start]

theorem matrix (u : Base) (l r ε x : ℝ) (i j : Fin 3) :
    2*ell u*k u l r ε x i j = (doubled u l r ε x).entry i j := by
  have he := ell_pos u
  have hn := density_pos l r ε x
  fin_cases i <;> fin_cases j <;>
    simp [k,start,doubled,Sym.entry,space,gamma,tr] <;> field_simp
  ring

theorem periodic (u : Base) (l r ε : ℝ) (i j : Fin 3) :
    Function.Periodic (fun x => k u l r ε x i j) (2*π) := by
  intro x
  apply mul_left_cancel₀ (show 2*ell u ≠ 0 from (mul_pos two_pos (ell_pos u)).ne')
  simp only [matrix,doubled,P,cos_add_two_pi,density_periodic l r ε _,cross_periodic _ _ l r ε _]

theorem smooth (hr : 0 < r) (u : Base) (l : ℝ) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun a : ℝ × ℝ => k u l r a.1 a.2 i j) := by
  have hn := smooth_density l r
  have hv := smooth_cross hr (area u) (u 1) l
  have h0 : ∀ a : ℝ × ℝ, 4*density l r a.1 a.2 ≠ 0 :=
    fun _ => (mul_pos (by norm_num) (density_pos ..)).ne'
  fin_cases i <;> fin_cases j <;> simp [k,start,space,gamma,P,tr] <;>
    fun_prop (disch := exact h0 _)

end
end Tidal.Data
