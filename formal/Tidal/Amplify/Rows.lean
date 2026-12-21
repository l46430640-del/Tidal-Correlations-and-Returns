import Tidal.Amplify.Pair
import Tidal.AreaWave.System

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Amplify
noncomputable section
open scoped NNReal

open Weighted Real AreaWave
open scoped ContDiff ENat
variable {U Z J C E w x : ℝ} {k : ℕ} {f g : Row}

def col (f : Row) (i : Fin 6) (y : ℝ) := f y i
def vel (f : Row) (i : Fin 6) (y : ℝ) := speeds (f y) i
def src (f : Row) (i : Fin 6) (y : ℝ) := force (f y) i

structure Background (w : ℝ) (k : ℕ) (x C U Z J : ℝ) (g : Row) : Prop where
  fixed : ∀ i : Fin 6, i < 2 → ∀ y, g y i = g x i
  light : exp (g x 0) ≤ C
  rate : exp (g x 1) ≤ Z
  wave : ∀ i : Fin 6, 2 ≤ i → Control w k x (col g i) (C*U)
  grad : ∀ i : Fin 6, Control w k x (fun y => vel g i x*deriv (col g i) y)
    (C*Exposure.coeff U Z J)

def Delta (w : ℝ) (k : ℕ) (x E : ℝ) (f g : Row) :=
  ∀ i, Control w k x (col f i-col g i) E

def W (f : Row) (x : ℝ) := (f x 2+f x 3)/2
def Y (f : Row) (x : ℝ) := (f x 2-f x 3)/2
def M (f : Row) (x : ℝ) := (f x 4+f x 5)/2
def N (f : Row) (x : ℝ) := (f x 4-f x 5)/2

namespace Background
variable (h : Background w k x C U Z J g) (hd : Delta w k x E f g)
include h hd

theorem fixed_delta {i : Fin 6} (hi : i < 2) :
    Control w k x (fun y => f y i-g x i) E := by
  apply (hd i).cong
  filter_upwards with y; simp only [Pi.sub_apply,col,h.fixed i hi y]

theorem paired {i : Fin 6} (hi : 2 ≤ i) :
    Pair w k x C U E (col f i) (col g i) := ⟨h.wave i hi,hd i⟩

theorem pairs :
    Pair w k x C U E (W f) (W g) ∧ Pair w k x C U E (Y f) (Y g) ∧
    Pair w k x C U E (M f) (M g) ∧ Pair w k x C U E (N f) (N g) := by
  have h₁ := (h.paired hd (i := 2) le_rfl).split (h.paired hd (i := 3) (by decide))
  have h₂ := (h.paired hd (i := 4) (by decide)).split (h.paired hd (i := 5) (by decide))
  exact ⟨h₁.1,h₁.2,h₂⟩

theorem drift (hi : Input C U Z J E) :
    Control w k x (fun y => exp (f y 1)-exp (g y 1)) (unitCost k C U Z J E) := by
  apply (hi.drift h.rate (h.fixed_delta hd (by decide))).cong
  filter_upwards with y; rw [h.fixed 1 (by decide) y]

theorem twist {p q : ℝ → ℝ} (hi : Input C U Z J E) (hp : Pair w k x C U E p q) :
    Control w k x (fun y => exp (f y 1)*p y-exp (g y 1)*q y) (2*unitCost k C U Z J E) := by
  apply (hp.twist hi h.rate (h.fixed_delta hd (by decide))).cong
  filter_upwards with y; rw [h.fixed 1 (by decide) y]

end Background

end
end Tidal.Amplify
