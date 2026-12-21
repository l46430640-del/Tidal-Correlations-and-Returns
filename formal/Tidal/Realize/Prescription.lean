import Tidal.Track.Data
import Tidal.Jets.Reality

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Realize
noncomputable section
open scoped NNReal

open Bounds Strip Jets Singular
variable {α : Type*} {s : Scale α} {A : α → ℝ} {m k : ℕ} {δ G : ℝ}

inductive Field
  | f | w | n | M | F
  deriving DecidableEq

instance : Fintype Field where
  elems := {.f,.w,.n,.M,.F}
  complete i := by cases i <;> simp

/-- The extra scalar is the prescribed central d. -/
abbrev Index (m : ℕ) := Option (Field × Fin m)
abbrev Vector (m : ℕ) := Index m → ℝ
abbrev Params (m : ℕ) := Index m → ℂ
abbrev Domain (m : ℕ) := ℂ × Params m
abbrev realSlice (m : ℕ) := plane (realVec (Index m))

def pick (m : ℕ) (j : Field) (k : ℕ) : Index m :=
  if h : k < m then some (j,⟨k,h⟩) else none

def order : Index m → ℕ
  | none => 0
  | some (_,k) => k.val

def embed (d : Vector m) : Params m := fun j => d j

theorem embed_real (d : Vector m) : Disk.IsReal (embed d) := fun _ => rfl

def poly (d : Vector m) (j : Field) := polynomial m (embed d) (pick m j)
def coeff (d : Vector m) (k : ℕ) (x : Domain m) :=
  2 * poly d .n x * (poly d .w x - k)

def forwardSlope (d : Vector m) :=
  forward (axis (Params m)) (coeff d) (poly d .M) (poly d .F)

def completed (d : Vector m) := prescribe m (coeff d) (poly d .M) (poly d .F)

def family (d : α → Vector m) : Track.Data α (Domain m) where
  w i := poly (d i) .w
  f i := poly (d i) .f
  n i := poly (d i) .n
  d i := varied (embed (d i)) none
  slope j i := completed (d i) j

/-- The only slope tests are on the forward recursion with the
unvaried Taylor data. No hypothesis is made on the last slope. -/
structure Input (s : Scale α) (A : α → ℝ) (d : α → Vector m) (δ G : ℝ) : Prop where
  positive : 0 < m
  even : Even m
  late : Late s A
  size : Bounds.Bounded s A
  numbers : Bounds.Bounded s d
  margin : 0 < δ
  gap : ∀ᶠ i in s.l, m + 2 + δ ≤ d i (pick m .w 0) ∧ d i (pick m .w 0) ≤ G ∧
    δ*A i ≤ -d i (pick m .f 0) ∧ δ*A i ≤ A i + d i (pick m .f 0) ∧
    d i none ≤ -δ*A i ∧ 0 < d i (pick m .n 0)
  density : Away s (fun i => d i (pick m .n 0))
  active : ∀ k < m, Away s (fun i => forwardSlope (d i) (k+1) 0)

theorem rule (d : Vector m) (hk : k < m) :
    completed d (k+2) = completed d k +
      D (axis (Params m)) (coeff d k / completed d (k+1)) :=
  reverse_rule hk

theorem stop (d : Vector m) : completed d (m+1) = 0 := by
  unfold completed prescribe finish
  rw [reverse_last (Nat.le_succ m),Pass.last]

end
end Tidal.Realize
