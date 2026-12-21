import Tidal.Takeoff.Tangent
import Tidal.Takeoff.Encode

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Takeoff
noncomputable section
open scoped NNReal

open Real
open scoped ContDiff ENat
variable {ν r g θ σ : ℝ} {f : Point → ℝ} {z : Point} {k m : ℕ}

def cap (z : Point) := 1-cos z.2.2
def back (z : Point) := z.1*(1+cos z.2.2)
def skew (z : Point) := (cap z - back z) / (cap z + back z)
def height (z : Point) := log 2 - log (cap z + back z)
def speed (z : Point) := z.2.1 * skew z
def first (ν : ℝ) (z : Point) := -ν*(1-z.1)*skew z / (cap z + back z)
def second (z : Point) := -z.2.1 * sin z.2.2

def family (ν : ℝ) : ℕ → Point → ℝ
  | 0 => first ν
  | 1 => second
  | k+2 => family ν k + tangent ν (fun z => 2 * (speed z - k) / family ν (k+1) z)

theorem product_cap (ht : sin θ ≠ 0) (hs : σ^2 = 1) :
    (1-σ*cos θ) ≠ 0 ∧ (1+σ*cos θ) ≠ 0 := by
  have h : (1-σ*cos θ)*(1+σ*cos θ) ≠ 0 := by
    rw [show (1-σ*cos θ)*(1+σ*cos θ) = sin θ ^ 2 by
      linear_combination -(sin_sq_add_cos_sq θ) - (cos θ)^2 * hs]
    exact pow_ne_zero _ ht
  exact ⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩

theorem at_face (ht : sin θ ≠ 0) (g : ℝ) :
    cap (0,g,θ) + back (0,g,θ) ≠ 0 := by
  simpa [cap,back] using (product_cap ht (σ := 1) (by norm_num)).1

theorem speed_zero (ht : sin θ ≠ 0) (g : ℝ) :
    speed (0,g,θ) = g := by
  have hc : 1 - cos θ ≠ 0 := by simpa [cap,back] using at_face ht g
  simp [speed,skew,cap,back,div_self hc]

theorem fields_smooth (h : cap z + back z ≠ 0) (ν : ℝ) :
    ContDiffAt ℝ ∞ height z ∧ ContDiffAt ℝ ∞ speed z ∧
    ContDiffAt ℝ ∞ (first ν) z ∧ ContDiffAt ℝ ∞ second z := by
  have hc : ContDiffAt ℝ ∞ cap z := by unfold cap; fun_prop
  have hb : ContDiffAt ℝ ∞ back z := by unfold back; fun_prop
  have hs : ContDiffAt ℝ ∞ skew z := (hc.sub hb).div (hc.add hb) h
  exact ⟨contDiffAt_const.sub ((hc.add hb).log h), (by unfold speed; fun_prop),
    (by unfold first; fun_prop (disch := assumption)), (by unfold second; fun_prop)⟩

theorem family_smooth (h : cap z + back z ≠ 0)
    (ha : ∀ i < k, family ν (i+1) z ≠ 0) :
    ContDiffAt ℝ ∞ (family ν k) z := by
  obtain ⟨_,hw,hM,hF⟩ := fields_smooth h ν
  induction k using Nat.twoStepInduction with
  | zero => exact hM
  | one => exact hF
  | more i h₀ h₁ =>
    rw [family]
    exact (h₀ fun j hj => ha j (by omega)).add (tangent_smooth
      ((contDiffAt_const.mul (hw.sub contDiffAt_const)).div
        (h₁ fun j hj => ha j (by omega)) (ha i (by omega))) _)

end
end Tidal.Takeoff
