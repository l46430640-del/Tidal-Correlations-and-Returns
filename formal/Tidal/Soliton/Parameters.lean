import Tidal.Soliton.Uniform
import Tidal.Strip.Signed
import Tidal.Leg.Passage

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Soliton
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {s : Scale α} {R : Submodule ℝ X} {e : X} {i : Bool} {a b : α → ℝ}

/-- Incoming active height H-rT and twist intercept d.
The two incoming slopes are j (active) and o (other). -/
structure Parameters (α X : Type*) where
  r : α → X → ℂ
  n : α → X → ℂ
  j : α → X → ℂ
  o : α → X → ℂ
  H : α → X → ℂ
  d : α → X → ℂ

namespace Parameters
variable (p : Parameters α X)

def l (a : α) (x : X) := Complex.log (p.n a x)
def coeff (a : α) (x : X) := 2 * p.n a x * p.r a x
def ratio (a : α) (x : X) := p.j a x / p.coeff a x
def ell := logAbs p.ratio
def width (a : α) (x : X) := p.n a x / p.j a x
def drift (i : Bool) (a : α) (x : X) := 1 - (p.r a x + Leg.flag i)^2 / 4

def incoming (z : α × ℝ) (x : X) := p.H z.1 x - p.r z.1 x * z.2
def line (i : Bool) (z : α × ℝ) (x : X) := p.d z.1 x + p.drift i z.1 x * z.2
def phase (z : α × ℝ) (x : X) := p.ell z.1 x - p.incoming z x
def height (z : α × ℝ) (x : X) := p.ell z.1 x + roof (p.phase z x)
def speed (z : α × ℝ) (x : X) := p.r z.1 x * tilt (p.phase z x)
def displacement (z : α × ℝ) (x : X) := p.width z.1 x * (p.speed z x + p.r z.1 x)
def twist (i : Bool) (z : α × ℝ) (x : X) :=
  p.line i z x + Leg.flag i * (p.height z x - p.incoming z x) / 2

def flux (z : α × ℝ) (x : X) :=
  Complex.exp (-2 * p.height z x) * Complex.exp (-p.l z.1 x) * p.j z.1 x

def profile (i : Bool) (e : X) (z : α × ℝ) (x : X) : State
  | .f => p.height z x
  | .w => p.speed z x
  | .l => p.l z.1 x
  | .m => p.j z.1 x
  | .d => p.twist i z x
  | .s => Jets.D e (p.height z) x
  | .p => p.o z.1 x + Jets.D e (p.displacement z) x

end Parameters

structure Good (s : Scale α) (R : Submodule ℝ X) (p : Parameters α X) : Prop where
  r : Datum s R p.r
  n : Datum s R p.n
  j : Datum s R p.j
  o : Datum s R p.o
  H : Datum s R p.H
  d : Datum s R p.d
  pos : ∀ᶠ a in s.l, 0 < (p.n a 0).re
  na : Away s (fun a => p.n a 0)
  ra : Away s (fun a => p.r a 0)
  ja : Away s (fun a => p.j a 0)

variable {p : Parameters α X}

namespace Good
variable (q : Good s R p)
include q

theorem l : Datum s R p.l := q.n.log q.na q.pos

theorem invn : Datum s R (fun a x => Complex.exp (-p.l a x)) := by
  apply (q.n.inverse q.na).congr
  filter_upwards [(q.n.tame.apart q.na).ne] with z hz
  rw [Parameters.l,Complex.exp_neg,Complex.exp_log hz]

theorem coeff : Datum s R p.coeff :=
  ((Datum.const (c := 2) (by simp)).mul q.n).mul q.r

theorem ca : Away s (fun a => p.coeff a 0) :=
  ((Away.const s (d := (2:ℂ)) (by norm_num)).mul q.na).mul q.ra

theorem ratio : Datum s R p.ratio := q.j.div q.coeff q.ca

theorem apart : Away s (fun a => p.ratio a 0) :=
  q.ja.div q.coeff.tame.central q.ca.ne

theorem ell : Datum s R p.ell := q.ratio.logAbs q.apart

theorem width : Datum s R p.width := q.n.div q.j q.ja

theorem drift (i : Bool) : Datum s R (p.drift i) := by
  have hi : Datum s R (fun _ _ => Leg.flag i) := .const (by cases i <;> simp [Leg.flag])
  exact (Datum.const (c := 1) rfl).sub (((q.r.add hi).power 2).scale (c := 4) (by simp))

theorem square : ∀ᶠ z in (s.space X).l,
    Complex.exp (p.ell z.1 z.2) ^ 2 = p.ratio z.1 z.2 ^ 2 := by
  filter_upwards [q.ratio.exp_logAbs q.apart] with z hz
  rw [Parameters.ell,hz,orient_square]

theorem size_ell : Datum s R (fun a x => Complex.exp (-2 * p.ell a x)) := by
  apply ((q.ratio.inverse q.apart).power 2).congr
  filter_upwards [q.square] with z hz
  rw [neg_mul,Complex.exp_neg,two_mul,Complex.exp_add,← pow_two,hz,inv_pow]

theorem offset {δ : ℝ} (ha : Late s a) (hd : 0 < δ) :
    ∀ᶠ i in s.l, |(p.ell i 0).re| ≤ δ * a i :=
  logAbs_small q.ratio.tame.central q.apart ha hd

end Good

end
end Tidal.Soliton
