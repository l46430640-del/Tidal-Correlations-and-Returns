import Tidal.Hodge.Pairs
import Tidal.Gauge.Volume

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Hodge
noncomputable section
open scoped NNReal

open Tidal.Frame Axis Tides
open scoped Matrix
variable {C D : Axis → Axis → Axis → Axis → ℝ} {M N : Mat}

def leg (i : Axis) : Boost.Four := fun j => if j = i then 1 else 0

/-- The oriented volume form, using the imaginary part of the
complex bilinear form on bivectors. -/
def volumeForm (i j k l : Axis) := -(Gauge.pair (leg i) (leg j) (leg k) (leg l)).im

theorem orientation : volumeForm O X Y B = 1 := by
  simp [volumeForm,Gauge.pair,leg,Boost.wedge,space,plus,minus,Fin.sum_univ_three]

theorem flip (i j k l : Axis) : volumeForm j i k l = -volumeForm i j k l := by
  have he (u) : Boost.wedge (leg j) (leg i) u = -Boost.wedge (leg i) (leg j) u := by
    apply Complex.ext <;> simp [Boost.wedge] <;> ring
  simp [volumeForm,Gauge.pair,he,Finset.sum_neg_distrib]

theorem swap (i j k l : Axis) : volumeForm i k j l = -volumeForm i j k l := by
  have hh (a b c d) : volumeForm a b c d = volumeForm b c a d := by
    rw [volumeForm,volumeForm,Gauge.cycle]
  rw [hh i k j,flip j k,← hh i j k]

theorem reverse (i j k l : Axis) : volumeForm i j l k = -volumeForm i j k l := by
  have hh (a b c d) : volumeForm a b c d = volumeForm c d a b := by
    simp only [volumeForm,Gauge.pair,mul_comm]
  rw [hh i j l k,flip k l,hh k l i j]

def dual (C : Tensor) (i j k l : Axis) :=
  sumPair (fun a b => volumeForm i j a b*C a b k l)/2

theorem dual_skew (h : Skew C) : Skew (dual C) := by
  constructor
  · intro i j k l
    simp only [dual,sumPair,contract,flip i j]
    ring
  intro i j k l
  simp only [dual,sumPair,contract,h.columns _ _ k l]
  ring

theorem dual_value (h : Skew C) (i j k l : Axis) :
    dual C i j k l = ∑ m, (volumeForm i j (plus m) (minus m)*C (plus m) (minus m) k l -
        volumeForm i j (space m) O*C (space m) O k l) := by
  rw [dual,pairs,mul_div_cancel_left₀ _ two_ne_zero]
  · intro a b
    rw [reverse i j a b,h.rows a b,neg_mul_neg]
  intro a
  rw [show C a a k l = 0 by linarith only [h.rows a a k l],mul_zero]

theorem blocks (h : Skew C) (i : Fin 3) (k l : Axis) :
    dual C (space i) O k l = -C (plus i) (minus i) k l ∧
      dual C (plus i) (minus i) k l = C (space i) O k l := by
  rw [dual_value h,dual_value h]
  fin_cases i <;> simp [Fin.sum_univ_three,volumeForm,Gauge.pair,leg,
    Boost.wedge,space,plus,minus]

end
end Tidal.Hodge
