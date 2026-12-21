import Tidal.Strip.Extend

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Singular
noncomputable section
open scoped NNReal

open Bounds Strip

/-- The seven evolution equations, in the order of the terminal weights. -/
inductive Slot
  | w | f | d | l | m | s | p
  deriving DecidableEq

instance : Fintype Slot where
  elems := {.w,.f,.d,.l,.m,.s,.p}
  complete i := by cases i <;> simp

abbrev State := Slot → ℂ

/-- Value and spatial jet of the reference solution at one spacetime point.
The last four entries are the derivatives of f, l, M, and the second
derivative of f. -/
structure Free where
  T : ℂ
  γ : ℂ
  g : ℂ
  f : ℂ
  d : ℂ
  l : ℂ
  m : ℂ
  s : ℂ
  lx : ℂ
  mx : ℂ
  sx : ℂ

namespace Free

variable (b : Free) (u v : State)

def ρ := Complex.exp (-b.γ*b.T)

def diag : State
  | .w => 2*b.γ
  | .p => 2*(1+b.g)-b.γ
  | _ => b.γ

def speed := b.g + b.ρ^2 * u .w
def height := b.f + b.ρ * u .f
def twist := b.d + b.ρ * u .d
def logn := b.l + b.ρ * u .l
def momentum := b.m + b.ρ * u .m
def slope := b.s + b.ρ * u .s

def invn := Complex.exp (-b.logn u)

/-- The three small squared amplitudes R², Z², D² divided by ρ². -/
def rad := Complex.exp (2*b.γ*b.T - 2*b.T)
def pol := Complex.exp (2*b.γ*b.T - 2*(b.T + b.height u))
def curv := Complex.exp (2*b.γ*b.T + 2*b.twist u)

def lognX := b.lx + b.ρ * v .l
def momentumX := b.mx + b.ρ * v .m
def slopeX := b.sx + b.ρ * v .s

def rhs : State
  | .w =>
      b.rad * b.invn u ^ 2 * (b.slopeX v - b.lognX v * b.slope u) +
      b.pol u * b.invn u ^ 2 * (b.momentum u ^ 2 - b.rad * u .p ^ 2) +
      b.curv u * b.speed u / 2
  | .f => b.ρ * u .w
  | .d => b.ρ * (b.curv u - u .w * (b.speed u + b.g) -
      b.invn u ^ 2 * (b.pol u * (b.momentum u ^ 2 + b.rad * u .p ^ 2) +
        b.rad * b.slope u ^ 2)) / 4
  | .l => -b.ρ * b.curv u / 2
  | .m => b.rad * b.invn u * (v .p - b.lognX v * u .p)
  | .s => b.ρ * v .w
  | .p => 2*b.ρ^2 * u .w * u .p +
      b.ρ * b.invn u * (b.momentumX v - b.lognX v * b.momentum u -
        2 * b.slope u * b.momentum u)

theorem affine : LinearJet (b.rhs u) := by
  have hl : LinearJet b.lognX :=
    (LinearJet.const (ι := Slot) b.lx).add ((LinearJet.proj Slot.l).left b.ρ)
  have hm : LinearJet b.momentumX :=
    (LinearJet.const (ι := Slot) b.mx).add ((LinearJet.proj Slot.m).left b.ρ)
  have hs : LinearJet b.slopeX :=
    (LinearJet.const (ι := Slot) b.sx).add ((LinearJet.proj Slot.s).left b.ρ)
  apply LinearJet.vector
  intro i
  cases i with
  | w => exact (((hs.sub (hl.right _)).left _).add (.const _)).add (.const _)
  | m => exact ((LinearJet.proj Slot.p).sub (hl.right _)).left _
  | s => exact (LinearJet.proj Slot.w).left _
  | p => exact (LinearJet.const _).add (((hm.sub (hl.right _)).sub (.const _)).left _)
  | _ => exact .const _

end Free

end
end Tidal.Singular
