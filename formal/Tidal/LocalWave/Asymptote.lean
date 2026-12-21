import Tidal.LocalWave.RealAxis
import Tidal.Strip.RayLimit
import Tidal.Singular.Kinematics

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LocalWave
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {s : Scale α} {p : α → P} {a : α → ℝ} {ha : Late s a} {S : Submodule ℝ P}
  {u : α × ℝ → ℂ × P → State} {Q : α × ℝ → ℂ × P → ℂ}
variable {r : EndData α (ℂ × P)} {γ : ℝ} {h : Margins s (plane S) r γ}
variable (q : Terminal h (Jets.axis P) u Q)
  (hp : Over (s.space (ℂ × P)) (s.space ℝ) (fun z => (z.1,(z.2:ℂ),p z.1)))
  (hr : ∀ᶠ i in s.l, p i ∈ S) (c : α → ℝ)

def U (t : ℝ) (y : Values) : Fin 4 → ℝ
  | 0 => y .w
  | 1 => amplitude t y
  | 2 => gradient t y
  | 3 => shear y

def rest (g : ℝ) (i : Fin 4) := if i = 0 then g else 0

def Wave.rates (w : Wave) (t x : ℝ) := U t (w.y t x)
def Wave.scaled (w : Wave) (t x : ℝ) (j : Fin 4) :=
  speed t (w.y t x) * deriv (fun r => w.rates t r j) x

structure Wave.Limit (w : Wave) (x g n b : ℝ) : Prop where
  values : ∀ j, Tendsto (fun y : ℝ × ℝ => w.rates y.1 y.2 j) (approaching x) (𝓝 (rest g j))
  scales : ∀ j, Tendsto (fun y : ℝ × ℝ => w.scaled y.1 y.2 j) (approaching x) (𝓝 0)
  twist : Tendsto (fun y : ℝ × ℝ => D (w.y y.1 y.2)) (approaching x) (𝓝 0)
  density : Tendsto (fun y : ℝ × ℝ => LocalWave.density (w.y y.1 y.2)) (approaching x) (𝓝 n)
  potential : Tendsto (Function.uncurry w.q) (approaching x) (𝓝 b)

theorem components_cast (t : ℝ) (y : Values) (j : Fin 4) :
    (U t y j:ℂ) = component t (complexify y) j := by
  fin_cases j <;>
    simp [U,amplitude,gradient,shear,component,light,invn,inverse,Y,Z,speed,complexify,
      Complex.ofReal_exp,mul_right_comm]

theorem speed_cast (t : ℝ) (y : Values) :
    (speed t y:ℂ) = light t (complexify y) := by
  simp [speed,inverse,light,invn,complexify,Complex.ofReal_exp]

include q hp hr

omit [FiniteDimensional ℂ P] in
theorem actual :
    ∀ᶠ z in (s.space ℝ).l, ∀ t ≥ r.start z.1,
      complexify ((onRay u Q p c z.1).y t z.2) = u (z.1,t) (z.2,p z.1) := by
  have hy := eventually_all.mpr fun i => (q.exact.1.reg i).real
  filter_upwards [hp.tends.eventually (slices.mp hy),Scale.lift ℝ hr] with z hz hr' t ht
  exact of_real (fun i => hz t ht i ⟨rfl,hr'⟩)

theorem actual_gradient (j : Fin 4) :
    ∀ᶠ z in (s.space ℝ).l, ∀ t ≥ r.start z.1,
      (onRay u Q p c z.1).scaled t z.2 j =
        (light t (u (z.1,t) (z.2,p z.1)) * Jets.D (Jets.axis P)
          (fun x => component t (u (z.1,t) x) j) (z.2,p z.1)).re := by
  have hd := (q.profile (axis_real S) j).1.diff
  filter_upwards [Scale.uniform_near (actual q hp hr c),hp.tends.eventually (slices.mp hd)]
    with z hz hl t ht
  let f := fun x => component t (u (z.1,t) x) j
  let w := onRay u Q p c z.1
  have he : (fun x => w.rates t x j) =ᶠ[𝓝 z.2] Jets.onLine f (p z.1) := by
    filter_upwards [hz] with x hx
    have hc := components_cast t (w.y t x) j
    rw [show complexify (w.y t x) = _ from hx t ht] at hc
    exact congrArg Complex.re hc
  have hm := speed_cast t (w.y t z.2)
  rw [show complexify (w.y t z.2) = _ from hz.self_of_nhds t ht] at hm
  change speed t (w.y t z.2) * deriv (fun x => w.rates t x j) z.2 = _
  rw [he.deriv_eq,(Jets.line_deriv (f := f) (p := p z.1) (t := z.2) (hl t ht)).deriv,← hm,
    Complex.re_ofReal_mul]

end
end Tidal.LocalWave
