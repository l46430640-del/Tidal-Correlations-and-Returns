import Tidal.LocalWave.Equation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Singular
noncomputable section
open scoped NNReal

open LocalWave
namespace Free
variable (b : Free) (u v : State)

def actual : State
  | .w => b.speed u
  | .f => b.height u
  | .d => b.twist u
  | .l => b.logn u
  | .m => b.momentum u
  | .s => b.slope u
  | .p => b.ρ * b.pol u * u .p

def actualX (gx dx : ℂ) : State
  | .w => gx + b.ρ^2 * v .w
  | .f => b.slope u
  | .d => dx + b.ρ * v .d
  | .l => b.lognX v
  | .m => b.momentumX v
  | .s => b.slopeX v
  | .p => b.ρ * (b.pol u * (-2*b.slope u)) * u .p + b.ρ * b.pol u * v .p

def du (i : Slot) := b.diag i * u i + b.rhs u v i

def actualT (gx : ℂ) : State
  | .w => (2*b.ρ*(-b.γ*b.ρ)) * u .w + b.ρ^2 * b.du u v .w
  | .f => b.g + (-b.γ*b.ρ*u .f + b.ρ * b.du u v .f)
  | .d => 1-b.g^2/4 + (-b.γ*b.ρ*u .d + b.ρ * b.du u v .d)
  | .l => -b.γ*b.ρ*u .l + b.ρ * b.du u v .l
  | .m => -b.γ*b.ρ*u .m + b.ρ * b.du u v .m
  | .s => gx + (-b.γ*b.ρ*u .s + b.ρ * b.du u v .s)
  | .p => (-b.γ*b.ρ*b.pol u + b.ρ*(b.pol u * (2*b.γ - 2*(1+b.speed u)))) * u .p +
      b.ρ * b.pol u * b.du u v .p

theorem area_eq : area b.T = b.ρ^2 * b.rad := by
  rw [area,ρ,rad,sq,← Complex.exp_add,← Complex.exp_add]
  congr 1
  ring

theorem other_eq : other b.T (b.actual u) = b.ρ^2 * b.pol u := by
  rw [other,actual,ρ,pol,sq,← Complex.exp_add,← Complex.exp_add]
  congr 1
  ring

theorem twist_eq : LocalWave.twist (b.actual u) = b.ρ^2 * b.curv u := by
  rw [LocalWave.twist,actual,ρ,curv,sq,← Complex.exp_add,← Complex.exp_add]
  congr 1
  ring

theorem length_eq : LocalWave.length (b.actual u) * b.pol u = b.rad := by
  rw [LocalWave.length,actual,pol,rad,← Complex.exp_add]
  congr 1
  ring

theorem active_eq : LocalWave.length (b.actual u) * (b.actual u .p)^2 =
    b.ρ^2 * b.pol u * b.rad * u .p^2 := by
  rw [← b.length_eq u,actual.eq_7]
  ring

theorem invn_eq : LocalWave.invn (b.actual u) = b.invn u := rfl

theorem w_eq : b.actualT u v 0 .w =
    LocalWave.rhs b.T (b.actual u) (b.actualX u v 0 0) .w := by
  rw [LocalWave.rhs, b.area_eq,b.other_eq,b.twist_eq,b.active_eq,b.invn_eq]
  simp only [actualT,du,diag,rhs,actual,actualX]
  ring

theorem m_eq : b.actualT u v 0 .m =
    LocalWave.rhs b.T (b.actual u) (b.actualX u v 0 0) .m := by
  rw [LocalWave.rhs,b.invn_eq]
  simp only [actualT,du,diag,rhs,actualX,actual.eq_6,actual.eq_7,← b.length_eq u]
  ring

theorem d_eq : b.actualT u v 0 .d =
    LocalWave.rhs b.T (b.actual u) (b.actualX u v 0 0) .d := by
  rw [LocalWave.rhs,energy,b.area_eq,b.other_eq,b.twist_eq,b.active_eq,b.invn_eq]
  simp only [actualT,du,diag,rhs,actual,speed]
  ring

theorem physical (gx dx : ℂ) :
    b.actualT u v gx = LocalWave.rhs b.T (b.actual u) (b.actualX u v gx dx) := by
  funext i
  cases i with
  | w => exact b.w_eq u v
  | m => exact b.m_eq u v
  | d => exact b.d_eq u v
  | l => rw [LocalWave.rhs,b.twist_eq]; simp only [actualT,du,diag,rhs]; ring
  | p =>
    rw [LocalWave.rhs,b.other_eq,b.invn_eq]
    simp only [actualT,du,diag,rhs,actual,actualX,speed]
    ring
  | f | s => simp only [LocalWave.rhs,actualT,du,diag,rhs,actual,actualX,speed]; ring

end Free

end
end Tidal.Singular
