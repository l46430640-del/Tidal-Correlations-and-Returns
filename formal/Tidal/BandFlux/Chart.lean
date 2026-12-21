import Tidal.Areal.Flux
import Tidal.Flux.Twist

open Set Filter Topology Metric MeasureTheory
namespace Tidal.BandFlux
noncomputable section
open scoped NNReal

open Real Flux Areal
open Turn (State)
open scoped ENNReal Classical
variable {A N H L C T : ℝ} {B : Set ℝ} {S : Set Screen} {u v : Screen} {x : State}


/-! Parameters (T,a,r,Λ), where a=p/r is the signed larger root
times two. The pole of the logarithmic r measure is removable. -/

def sheet (u : Screen) : Screen :=
  ![u 0,u 1*u 2,
    log (u 1) - log 2 + log (1+u 2^2*exp (u 3)) - log (1+exp (u 3)),
    2*log (u 1)+2*log (1-u 2^2)+u 3-2*log (1+exp (u 3))]

def atZero (u : Screen) := crossing (sheet u)

def Good (u : Screen) := u 1 ≠ 0 ∧ u 2 ∈ Ioo (0:ℝ) 1

theorem Good.small (h : Good u) : 0 < 1-u 2^2 := by
  nlinarith [h.2.1,h.2.2]

def coord (i : Fin 4) : Screen →L[ℝ] ℝ := ContinuousLinearMap.proj i

def jet (u : Screen) : Block :=
  let a := u 1
  let r := u 2
  let z := exp (u 3)
  let d := (1+z)⁻¹ • (z • coord 3)
  ContinuousLinearMap.pi ![coord 0,a • coord 2 + r • coord 1,
    a⁻¹ • coord 1 + (1+r^2*z)⁻¹ •
      (r^2 • (z • coord 3) + z • ((2*r) • coord 2)) - d,
    (2:ℝ) • (a⁻¹ • coord 1) + (2:ℝ) • ((1-r^2)⁻¹ • (-((2*r) • coord 2))) +
      coord 3 - (2:ℝ) • d]

theorem derivative (hu : Good u) : HasStrictFDerivAt sheet (jet u) u := by
  have hd (i : Fin 4) : HasStrictFDerivAt (fun v => v i) (coord i) u :=
    hasStrictFDerivAt_apply _ _
  have hp := (hd 1).log hu.1
  have hr := (hd 2).pow 2
  have hz := (hd 3).exp
  have hw := (hz.const_add 1).log (by dsimp; positivity)
  have hi := ((hr.mul hz).const_add 1).log (by simp only [Pi.mul_apply]; positivity)
  have hj := (hr.const_sub 1).log hu.small.ne'
  apply hasStrictFDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hd 0
  · exact (hd 1).mul (hd 2)
  · simpa [jet,nsmul_eq_mul,sheet] using! ((hp.sub_const (log 2)).add hi).sub hw
  · simpa [jet,nsmul_eq_mul,sheet] using!
      ((((hp.const_mul 2).add (hj.const_mul 2)).add (hd 3)).sub (hw.const_mul 2))

end
end Tidal.BandFlux
