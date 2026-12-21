import Tidal.Island.Change

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Island
noncomputable section
open scoped NNReal

open Real LocalWave Weaver Quadrature
open scoped ContDiff ENat
variable {A B x y z t v C ρ P : ℝ} {W : Wave} {J K : Set ℝ}
  {g : World} {a : ℝ → ℝ} {u b : Values} {p : Point}
variable {F : ℝ → Values} {Q : ℝ → ℝ}

def Varies (t v : ℝ) (F : ℝ → Values) (b : Values) :=
  ∀ j, HasDerivAt (fun s => F s j) (evolution t (F t) b j + v*b j) t

def dY (t : ℝ) (u b : Values) := speed t u*(b .s-b .l*u .s)
def dU (t : ℝ) (u b : Values) := Z t u*inverse u*(b .m-(u .s+b .l)*u .m)
def dZ (u b : Values) := Y u*inverse u*(b .p+(u .s-b .l)*u .p)

theorem product (t : ℝ) (u : Values) : Z t u*Y u = exp (-t) := by
  rw [Z,Y,← exp_add]; congr 1; ring

namespace Varies
variable (h : Varies t v F b)
include h

theorem w :
    HasDerivAt (fun s => F s .w)
      (D (F t)^2/2*F t .w + amplitude t (F t)^2 - shear (F t)^2 +
        speed t (F t)*dY t (F t) b+v*b .w) t := by
  apply (h .w).congr_deriv
  unfold dY; simp only [evolution]; ring

theorem grad :
    HasDerivAt (fun s => LocalWave.gradient s (F s))
      ((D (F t)^2/2-1)*LocalWave.gradient t (F t)+speed t (F t)*b .w+v*dY t (F t) b) t := by
  apply ((((hasDerivAt_id' t).neg.exp.mul (h .l).neg.exp).mul (h .s))).congr_deriv
  simp only [Pi.neg_apply,Pi.mul_apply,evolution,dY,LocalWave.gradient,speed,inverse]
  ring

theorem amp (hb : b .f = F t .s) :
    HasDerivAt (fun s => amplitude s (F s))
      (D (F t)^2/2*amplitude t (F t)-(1+F t .w)*amplitude t (F t)+
        LocalWave.gradient t (F t)*shear (F t)+speed t (F t)*dZ (F t) b+v*dU t (F t) b) t := by
  apply (((((hasDerivAt_id' t).add (h .f)).neg.exp).mul (h .l).neg.exp).mul
    (h .m)).congr_deriv
  simp only [Pi.neg_apply,Pi.mul_apply,Pi.add_apply,evolution,hb,dU,dZ,LocalWave.gradient,speed,amplitude,shear,← product t (F t),Y,Z,inverse]
  ring

theorem shear_rate (hb : b .f = F t .s) :
    HasDerivAt (fun s => shear (F s))
      (D (F t)^2/2*shear (F t)+F t .w*shear (F t)-LocalWave.gradient t (F t)*amplitude t (F t)+
        speed t (F t)*dU t (F t) b+v*dZ (F t) b) t := by
  apply (((h .f).exp.mul (h .l).neg.exp).mul (h .p)).congr_deriv
  simp only [Pi.neg_apply,Pi.mul_apply,evolution,hb,dU,dZ,LocalWave.gradient,speed,amplitude,shear,← product t (F t),Y,Z,inverse]
  ring

end Varies

end
end Tidal.Island
