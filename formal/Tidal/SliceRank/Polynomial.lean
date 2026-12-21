import Tidal.SliceRank.Triple
import Mathlib.Algebra.Polynomial.Roots

open Set Filter Topology Metric MeasureTheory
namespace Tidal.SliceRank
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped Classical ComplexConjugate
variable {H n p W J E t θ s x y : ℝ} {z : ℂ} {o : Orbit}

open Polynomial

namespace Cubic

def reverse (u : Cubic) : Cubic := ⟨u.d,u.c,u.b,u.a⟩

def poly (u : Cubic) : Polynomial ℂ := C (u.a : ℂ) + C (u.b : ℂ) * X + C (u.c : ℂ) * X^2 + C (u.d : ℂ) * X^3

theorem degree (u : Cubic) : u.poly.natDegree ≤ 3 := by
  unfold poly
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le ?_ ((natDegree_C_mul_le ..).trans ?_))
    ((natDegree_C_mul_le ..).trans ?_)) ((natDegree_C_mul_le ..).trans ?_)
  all_goals simp

theorem read (u : Cubic) (z : ℂ) : u.poly.eval z = u.eval z := by
  simp [poly,Cubic.eval]

theorem reflected (u : Cubic) (hz : ‖z‖ = 1) :
    u.reverse.eval z = z^3 * conj (u.eval z) := by
  have hi : z * conj z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
  simp only [Cubic.eval,reverse,map_add,map_mul,map_pow,Complex.conj_ofReal]
  calc
    _ = ↑u.a*z^3 + ↑u.b*z^2*(z*conj z) + ↑u.c*z*(z*conj z)^2 + ↑u.d*(z*conj z)^3 := by
      rw [hi]; ring
    _ = _ := by ring

def test (u v : Cubic) := u.poly * v.reverse.poly + u.reverse.poly * v.poly

theorem test_value (u v : Cubic) (hz : ‖z‖ = 1) :
    (u.test v).eval z = z^3 * ↑(2*(u.eval z * conj (v.eval z)).re) := by
  rw [test,eval_add,eval_mul,eval_mul,read,read,read,read,reflected _ hz,reflected _ hz,
    ← Complex.add_conj,map_mul,starRingEnd_self_apply]
  ring

theorem bound (u v : Cubic) {w : ℂ} (hw : ‖w‖ = 1) (h : 0 < (u.eval w * conj (v.eval w)).re) :
    ∃ B : Finset ℂ, B.card ≤ 6 ∧
      ∀ z : ℂ, ‖z‖ = 1 → (u.eval z * conj (v.eval z)).re = 0 → z ∈ B := by
  have hi : w ≠ 0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  have ht : u.test v ≠ 0 := by
    intro he
    have hd := test_value u v hw
    rw [he,eval_zero] at hd
    exact (mul_ne_zero (pow_ne_zero 3 hi) (Complex.ofReal_ne_zero.mpr (mul_pos two_pos h).ne')) hd.symm
  have deg (p q : Cubic) : (p.poly * q.poly).natDegree ≤ 6 :=
    natDegree_mul_le.trans (Nat.add_le_add p.degree q.degree)
  refine ⟨(u.test v).roots.toFinset,(Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (natDegree_add_le_of_degree_le (deg ..) (deg ..))),?_⟩
  intro z hz he
  rw [Multiset.mem_toFinset,mem_roots ht,IsRoot.def,test_value _ _ hz,he]
  simp

end Cubic

end
end Tidal.SliceRank
