import Tidal.Track.Aligned
import Tidal.Singular.Extension

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Track
noncomputable section
open scoped NNReal

open Bounds Strip
variable {α : Type*} {s : Scale α} {δ G : ℝ} {A : α → ℝ} {k m : ℕ}
open Soliton Singular
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {R : Submodule ℝ X}
  {e : X} {p : Parameters α X} {i : Bool} {u : α → X → ℂ} {j : α}

/-- The initial analytic family and the completed slope chain.
Index 0 is the other incoming slope, index 1 is the first active slope. -/
structure Data (α X : Type*) where
  w : α → X → ℂ
  f : α → X → ℂ
  n : α → X → ℂ
  d : α → X → ℂ
  slope : ℕ → α → X → ℂ

def wall : ℕ → Bool
  | 0 => false
  | k+1 => !wall k

theorem wall_even (hm : Even m) : wall m = false := by
  obtain ⟨n,rfl⟩ := hm
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n+1+(n+1) = n+n+1+1 by omega,wall,wall,ih]
    rfl

namespace Data
variable (d : Data α X)

def g (a : α) := (d.w a 0).re
def f0 (a : α) := (d.f a 0).re
def time (A : α → ℝ) := date A d.g d.f0
def coeff (a : α) (k : ℕ) (x : X) := 2 * d.n a x * (d.w a x - k)

def first (A : α → ℝ) : Parameters α X where
  r := d.w
  n := d.n
  o := d.slope 0
  j := d.slope 1
  H a x := d.w a x * A a - d.f a x
  d a x := d.d a x - (1 - d.w a x^2 / 4) * A a

def leg (d : Data α X) (A : α → ℝ) : ℕ → Parameters α X
  | 0 => d.first A
  | k+1 => (d.leg A k).step (wall k) (d.slope (k+2))

def start (A : α → ℝ) (m : ℕ) : EndData α X where
  start := d.time A m
  g := (d.leg A m).r
  f j x := -(d.leg A m).incoming (j,d.time A m j) x
  d j x := (d.leg A m).line false (j,d.time A m j) x
  l := (d.leg A m).l
  m := (d.leg A m).o

omit [NormedSpace ℂ X]

theorem rate (A : α → ℝ) (k : ℕ) (j : α) (x : X) :
    (d.leg A k).r j x = d.w j x - k := by
  induction k with
  | zero => simp [leg,first]
  | succ k ih =>
    rw [leg,show ((d.leg A k).step (wall k) (d.slope (k+2))).r j x =
      (d.leg A k).r j x - 1 from rfl,ih,Nat.cast_succ]
    ring

theorem density (A : α → ℝ) (k : ℕ) : (d.leg A k).n = d.n := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem active (A : α → ℝ) (k : ℕ) : (d.leg A k).j = d.slope (k+1) := by
  cases k <;> rfl

theorem other (A : α → ℝ) (k : ℕ) : (d.leg A k).o = d.slope k := by
  cases k with
  | zero => rfl
  | succ k => exact d.active A k

theorem height (A : α → ℝ) (k : ℕ) (j : α) (x : X) :
    (d.leg A k).coeff j x = d.coeff j k x := by
  rw [Parameters.coeff,d.rate,d.density,coeff]

theorem initial_height (A : α → ℝ) (j : α) (x : X) :
    (d.leg A 0).incoming (j,A j) x = -d.f j x := by
  simp [leg,first,Parameters.incoming]

theorem initial_twist (A : α → ℝ) (j : α) (x : X) :
    (d.leg A 0).line false (j,A j) x = d.d j x := by
  simp [leg,first,Parameters.line,Parameters.drift,Leg.flag]

end Data

structure Start (s : Scale α) (R : Submodule ℝ X) (e : X)
    (d : Data α X) (A : α → ℝ) (m : ℕ) (δ G : ℝ) : Prop where
  timing : Timing s A d.g d.f0 m δ G
  even : Even m
  w : Datum s R d.w
  f : Datum s R d.f
  n : Datum s R d.n
  twist : Datum s R d.d
  pos : ∀ᶠ j in s.l, 0 < (d.n j 0).re
  na : Away s (fun j => d.n j 0)
  neg : ∀ᶠ j in s.l, (d.d j 0).re ≤ -δ * A j
  slopes : ∀ k ≤ m, Datum s R (d.slope k)
  active : ∀ k < m, Away s (fun j => d.slope (k+1) j 0)
  rule : ∀ k < m, ∀ j, d.slope (k+2) j = d.slope k j +
    Jets.D e (d.coeff j k / d.slope (k+1) j)
  stop : ∀ j x, d.slope (m+1) j x = 0

end
end Tidal.Track
