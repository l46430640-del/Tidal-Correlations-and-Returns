import Tidal.Singular.Forcing

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Singular
noncomputable section
open scoped NNReal

open Bounds Strip
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {b : α × ℝ → X → Free} {u v : α × ℝ → X → State}
variable {s : Scale α} {γ : ℝ}

/-- Data at the beginning of the infinite final interval. The height
and twist are specified by their free asymptotes on this slice. -/
structure EndData (α X : Type*) where
  start : α → ℝ
  g : α → X → ℂ
  f : α → X → ℂ
  d : α → X → ℂ
  l : α → X → ℂ
  m : α → X → ℂ

namespace EndData
variable (p : EndData α X)

def elapsed (z : α × ℝ) : ℂ := (z.2:ℂ) - p.start z.1
def drift (i : α) (x : X) := 1 - (p.g i x)^2/4
def fLine (z : α × ℝ) (x : X) := p.f z.1 x + p.g z.1 x * p.elapsed z
def dLine (z : α × ℝ) (x : X) := p.d z.1 x + p.drift z.1 x * p.elapsed z
def sLine (e : X) (z : α × ℝ) (x : X) :=
  Jets.D e (p.f z.1) x + Jets.D e (p.g z.1) x * p.elapsed z
def sLineX (e : X) (z : α × ℝ) (x : X) :=
  Jets.D e (Jets.D e (p.f z.1)) x + Jets.D e (Jets.D e (p.g z.1)) x * p.elapsed z

def free (e : X) (γ : ℝ) (z : α × ℝ) (x : X) : Free :=
  ⟨z.2,γ,p.g z.1 x,p.fLine z x,p.dLine z x,p.l z.1 x,p.m z.1 x,
    p.sLine e z x,Jets.D e (p.l z.1) x,Jets.D e (p.m z.1) x,p.sLineX e z x⟩

end EndData

structure Margins (s : Scale α) (R : Submodule ℝ X) (p : EndData α X) (γ : ℝ) : Prop where
  late : Late s p.start
  size : Bounds.Bounded s p.start
  g : Datum s R p.g
  f : Datum s R p.f
  d : Datum s R p.d
  l : Datum s R p.l
  m : Datum s R p.m
  invn : Datum s R (fun i x => Complex.exp (-p.l i x))
  pos : 0 < γ
  small : γ ≤ 1/4
  gaps : ∀ᶠ z in (s.space X).l,
    2 + γ ≤ (p.g z.1 z.2).re ∧ (p.drift z.1 z.2).re ≤ -(2*γ) ∧
    2*γ*p.start z.1 ≤ p.start z.1 + (p.f z.1 z.2).re ∧
    (p.d z.1 z.2).re ≤ -(2*γ)*p.start z.1

namespace Margins
variable {p : EndData α X} (h : Margins s R p γ)

abbrev band (h : Margins s R p γ) : Band α := Band.ray h.late

include h

theorem member : ∀ᶠ z in h.band.scale.l, p.start z.1 ≤ z.2 := h.band.on_time

theorem lift {u : α → X → ℂ} (hu : Datum s R u) :
    Mild h.band R (fun z => u z.1) := Mild.base hu.tame hu.real

theorem elapsed : Mild h.band R (fun z _ => p.elapsed z) :=
  Mild.time.sub (h.lift (Datum.fixed h.size))

theorem fLine : Mild h.band R p.fLine :=
  (h.lift h.f).add ((h.lift h.g).mul h.elapsed)

theorem drift : Mild h.band R (fun z => p.drift z.1) :=
  (Mild.const (c := 1) rfl).sub (((h.lift h.g).pow 2).div (c := 4) (by simp))

theorem dLine : Mild h.band R p.dLine :=
  (h.lift h.d).add (h.drift.mul h.elapsed)

theorem sLine [FiniteDimensional ℂ X] (he : e ∈ R) : Mild h.band R (p.sLine e) :=
  (h.lift (h.f.spatial he)).add ((h.lift (h.g.spatial he)).mul h.elapsed)

theorem sLineX [FiniteDimensional ℂ X] (he : e ∈ R) : Mild h.band R (p.sLineX e) :=
  (h.lift ((h.f.spatial he).spatial he)).add
    ((h.lift ((h.g.spatial he).spatial he)).mul h.elapsed)

theorem clearance :
    ∀ᶠ z in (h.band.space X).l, 2+γ ≤ (p.g z.1.1 z.2).re ∧
      2*γ*z.1.2 ≤ z.1.2 + (p.fLine z.1 z.2).re ∧
      (p.dLine z.1 z.2).re ≤ -(2*γ)*z.1.2 := by
  filter_upwards [(h.band.fst.space X).tends.eventually h.gaps,Scale.lift X h.member]
    with z hz ht
  obtain ⟨hg,hv,hf,hd⟩ := hz
  simp only [EndData.fLine,EndData.dLine,EndData.elapsed,Complex.add_re,
    Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
    sub_self,mul_zero,sub_zero]
  have ht' := sub_nonneg.mpr ht
  have h₁ := mul_nonneg (show 0 ≤ 1+(p.g z.1.1 z.2).re - 2*γ by
    linarith [h.small]) ht'
  exact ⟨hg,by linarith,by linarith [mul_le_mul_of_nonneg_right hv ht']⟩

end Margins

end
end Tidal.Singular
