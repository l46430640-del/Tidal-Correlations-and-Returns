import Tidal.Strip.Regular
import Mathlib.Analysis.Calculus.Deriv.Pow

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ} {df dg : α × ℝ → X → ℂ}

/-- Either time along a normal or a real line in the parameter disk.
The same product rules will be used in both directions. -/
structure Path (α X : Type*) where
  dom : (α × ℝ) × X → Set ℝ
  atPt : (α × ℝ) × X → ℝ
  line : (α × ℝ) × X → ℝ → (α × ℝ) × X
  center : ∀ z, line z (atPt z) = z

def normal (B : Band α) : Path α X where
  dom z := B.times z.1.1
  atPt z := z.1.2
  line z t := ((z.1.1,t),z.2)
  center _ := rfl

def direction (e : X) : Path α X where
  dom _ := univ
  atPt _ := 0
  line z t := (z.1,z.2 + t • e)
  center z := by simp

def Rate (B : Band α) (P : Path α X) (f df : α × ℝ → X → ℂ) :=
  ∀ᶠ z in (B.space X).l,
    HasDerivWithinAt (fun t => f (P.line z t).1 (P.line z t).2)
      (df z.1 z.2) (P.dom z) (P.atPt z)

abbrev Time (B : Band α) (f df : α × ℝ → X → ℂ) := Rate B (normal B) f df
abbrev Space (B : Band α) (e : X) (f df : α × ℝ → X → ℂ) := Rate B (direction e) f df

variable {P : Path α X}

namespace Rate
omit [NormedSpace ℂ X]

theorem const (c : ℂ) : Rate B P (fun _ _ => c) (fun _ _ => 0) :=
  Filter.Eventually.of_forall fun _ => (hasDerivAt_const _ c).hasDerivWithinAt

theorem add (hf : Rate B P f df) (hg : Rate B P g dg) :
    Rate B P (fun z x => f z x + g z x) (fun z x => df z x + dg z x) := by
  filter_upwards [hf,hg] with z hz hz'
  exact hz.add hz'

theorem sub (hf : Rate B P f df) (hg : Rate B P g dg) :
    Rate B P (fun z x => f z x - g z x) (fun z x => df z x - dg z x) := by
  filter_upwards [hf,hg] with z hz hz'
  exact hz.sub hz'

theorem neg (hf : Rate B P f df) :
    Rate B P (fun z x => -f z x) (fun z x => -df z x) := by
  filter_upwards [hf] with z hz
  exact hz.neg

theorem mul (hf : Rate B P f df) (hg : Rate B P g dg) :
    Rate B P (fun z x => f z x * g z x) (fun z x => df z x * g z x + f z x * dg z x) := by
  filter_upwards [hf,hg] with z hz hz'
  have hm := hz.mul hz'
  simp only [P.center] at hm
  exact hm

theorem pow (hf : Rate B P f df) (n : ℕ) :
    Rate B P (fun z x => f z x ^ n) (fun z x => n * f z x ^ (n-1) * df z x) := by
  filter_upwards [hf] with z hz
  have hm := hz.fun_pow n
  simp only [P.center] at hm
  exact hm

theorem exp (hf : Rate B P f df) :
    Rate B P (fun z x => Complex.exp (f z x)) (fun z x => Complex.exp (f z x) * df z x) := by
  filter_upwards [hf] with z hz
  have hm := hz.cexp
  simp only [P.center] at hm
  exact hm

theorem left (hf : Rate B P f df) (c : ℂ) :
    Rate B P (fun z x => c * f z x) (fun z x => c * df z x) := by
  filter_upwards [hf] with z hz
  exact hz.const_mul c

theorem right (hf : Rate B P f df) (c : ℂ) :
    Rate B P (fun z x => f z x * c) (fun z x => df z x * c) := by
  filter_upwards [hf] with z hz
  exact hz.mul_const c

theorem div (hf : Rate B P f df) (c : ℂ) :
    Rate B P (fun z x => f z x / c) (fun z x => df z x / c) := by
  filter_upwards [hf] with z hz
  exact hz.div_const c

theorem eq (hf : Rate B P f df) (h : ∀ᶠ z in (B.space X).l, df z.1 z.2 = dg z.1 z.2) :
    Rate B P f dg := by
  filter_upwards [hf,h] with z hz he
  rwa [← he]

theorem point (hf : Rate B P f df) (h : ∀ z x, df z x = dg z x) :
    Rate B P f dg := hf.eq (.of_forall fun _ => h _ _)

end Rate

end
end Tidal.Strip
