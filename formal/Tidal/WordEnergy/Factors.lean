import Tidal.WordEnergy.Linear

open Set Filter Topology Metric MeasureTheory
namespace Tidal.WordEnergy
noncomputable section
open scoped NNReal

open Real BianchiIX Entropy
open scoped ENNReal
variable {x y t z : ℝ} {k i m : ℕ}


def line (D : Line) (x : ℝ) : ℕ → Line
  | 0 => D
  | k+1 => (line D x k).step (digits x k)

def first (x : ℝ) := line ⟨1,0,one_pos,le_rfl,zero_le_one⟩ x
def second (x : ℝ) := line ⟨1,1,one_pos,zero_le_one,le_rfl⟩ x

theorem left (x : ℝ) (k : ℕ) (ht : 0 ≤ t) :
    (first x k).atPoint t = gaussDenom (digits x) k t := by
  induction k generalizing t with
  | zero => simp [first,line,Line.atPoint,gaussDenom,gaussDenoms]
  | succ k ih =>
    change ((first x k).step (digits x k)).atPoint _ = _
    rw [Line.step_at _ _ ht,gaussDenom_succ _ _ ht,ih
      (gaussInv_pos (by exact_mod_cast (digits x k).pos) ht).le]

theorem right (x : ℝ) (k : ℕ) (ht : 0 ≤ t) :
    (second x k).atPoint t =
      gaussDenom (digits x) k t * (1+gaussWord (digitPrefix (digits x) k) t) := by
  induction k generalizing t with
  | zero => simp [second,line,Line.atPoint,gaussDenom,gaussDenoms,digitPrefix,gaussWord]
  | succ k ih =>
    change ((second x k).step (digits x k)).atPoint _ = _
    rw [Line.step_at _ _ ht,gaussDenom_succ _ _ ht,gaussWord_prefix_succ,ih
      (gaussInv_pos (by exact_mod_cast (digits x k).pos) ht).le]
    ring

def tail (x : ℝ) (k : ℕ) := gaussMap^[k] x
def scale (x : ℝ) (k : ℕ) := gaussDenom (digits x) k (tail x k)
def adjustment (x : ℝ) (k : ℕ) :=
  (first x k).mass (second x k) (tail x k)

theorem scale_pos (hx : Point x) (k : ℕ) : 0 < scale x k :=
  gaussDenom_pos _ _ (hx.iter k).1.1.le

theorem identity (hx : Point x) (k : ℕ) (ht : t ∈ Ioo (0:ℝ) 1) :
    (first x k).factor (second x k) (tail x k) t =
      (scale x k ^ 2 * (1+x) * log 2) *
      (|deriv (gaussWord (digitPrefix (digits x) k)) t| *
        gaussWeight (gaussWord (digitPrefix (digits x) k) t)) := by
  have hy : 0 < tail x k := (hx.iter k).1.1
  have he : gaussWord (digitPrefix (digits x) k) (tail x k) = x := hx.prefix k
  rw [Line.factor,left _ _ ht.1.le,right _ _ ht.1.le,left _ _ hy.le,right _ _ hy.le,
    he,abs_deriv_gaussWord_prefix _ _ ht.1.le,gaussWeight,scale]
  have hp := log_two_pos
  simp only [div_eq_mul_inv, mul_inv_rev, pow_two]
  field_simp

end
end Tidal.WordEnergy
