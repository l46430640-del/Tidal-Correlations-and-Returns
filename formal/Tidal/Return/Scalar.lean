import Tidal.Return.Impulse
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
A scalar alternative to the Lax matrix. Along an excursion write
J = A - C, E = P^2 + J^2 and I = (2g-P) E - 2n J^2. The constraint
expresses 2nI as a sum of squares. Its derivative along the motion gives
a bound on the variation of sqrt(I) in terms of the variation of g.
-/

open Set
namespace Tidal.Turn
noncomputable section

structure StateAt (P A C n F g : ℝ → ℝ) (t : ℝ) : Prop extends ArcAt P A C n F g t where
  twist : 0 < F t
  constraint : 4*n t*(g t+P t/2-n t) = energy P A C t + (F t)^2

variable {P A C n F g : ℝ → ℝ} {a b t G : ℝ}

def invariant (P A C n g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (2*g t-P t)*energy P A C t - 2*n t*(A t-C t)^2

theorem identity (h : StateAt P A C n F g t) :
    2*n t * invariant P A C n g t =
      (energy P A C t - 2*n t*P t)^2 + F t^2 * energy P A C t := by
  have he := congrArg (fun x => x*energy P A C t) h.constraint
  unfold invariant energy at *
  linarith only [he]

theorem scalar_deriv (h : StateAt P A C n F g t) :
    HasDerivAt (invariant P A C n g)
      (4*(energy P A C t - 2*n t*P t)*(A t*C t-C t^2)) t := by
  have hd := (((h.hg.const_mul 2).sub h.hp).mul (energy_deriv h.toArcAt)).sub
    ((h.hn.const_mul 2).mul ((h.ha.sub h.hc).pow 2))
  convert hd using 1
  all_goals first | rfl | skip
  have he := congrArg (fun x => x*(A t-C t)^2) h.constraint
  unfold energy at he
  norm_num [energy]
  linarith only [he]

theorem StateAt.small_n (h : StateAt P A C n F g t) :
    P t < 2*g t ∧ n t < 2*g t := by
  have he := h.constraint
  have hn := h.npos
  have hf := sq_pos_of_pos h.twist
  unfold energy at he
  have h1 : P t < 2*g t := by
    apply lt_of_mul_lt_mul_left _ hn.le
    linarith [sq_nonneg (2*n t-P t), sq_nonneg (A t-C t)]
  have h2 : n t < g t+P t/2 := by
    apply lt_of_mul_lt_mul_left _ hn.le
    linarith [sq_nonneg (P t), sq_nonneg (A t-C t)]
  exact ⟨h1, by linarith⟩

theorem StateAt.gpos (h : StateAt P A C n F g t) :
    0 ≤ A t*C t - C t^2 := by
  linarith [mul_le_mul_of_nonneg_right h.wall.2 h.cpos.le]

private theorem sqrt_control (h : StateAt P A C n F g t)
    (he : 0 < energy P A C t) (hn : n t ≤ G) :
    ∃ d, HasDerivAt (fun s => Real.sqrt (invariant P A C n g s)) d t ∧
      |d| ≤ 3 * Real.sqrt G * (A t*C t-C t^2) := by
  let I := invariant P A C n g t
  let J := energy P A C t - 2*n t*P t
  let r := A t*C t-C t^2
  have hg := h.npos.trans_le hn
  have hr : 0 ≤ r := h.gpos
  have hi : 0 < I := by
    apply pos_of_mul_pos_right (a := 2*n t) _ (by have := h.npos; positivity)
    unfold I
    rw [identity h]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_pos h.twist) he)
  have hsq : J^2 ≤ 2*n t * I := by
    change _ ≤ 2*n t * invariant P A C n g t
    rw [identity h]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) he.le)
  have hm : |2*J| ≤ 3*Real.sqrt G*Real.sqrt I := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hg.le, Real.sq_sqrt hi.le]
    linarith [mul_le_mul_of_nonneg_right hn hi.le, mul_pos hg hi]
  refine ⟨_, (scalar_deriv h).sqrt hi.ne', ?_⟩
  change |4*J*r/(2*Real.sqrt I)| ≤ 3*Real.sqrt G*r
  rw [abs_div, abs_of_pos (show 0 < 2*Real.sqrt I by positivity),
      div_le_iff₀ (show 0 < 2*Real.sqrt I by positivity),
      show 4*J*r = 2*(2*J)*r by ring, abs_mul, abs_mul, abs_of_nonneg hr,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_mul_of_nonneg_right hm hr]

theorem scalar_change (hab : a ≤ b) (h : ∀ t ∈ Icc a b, StateAt P A C n F g t)
    (he : ∀ t ∈ Icc a b, 0 < energy P A C t) :
    |Real.sqrt (invariant P A C n g b) - Real.sqrt (invariant P A C n g a)| ≤
      3 * Real.sqrt (2*g a) * (g b-g a) := by
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have down : MonotoneOn (fun s => -n s) (Icc a b) := by
    apply increasing
    intro t ht
    exact ⟨_, (h t ht).hn.neg, by linarith [sq_nonneg (F t)]⟩
  let W := fun s => Real.sqrt (invariant P A C n g s)
  let L := 3 * Real.sqrt (2*g a)
  have jet (t : ℝ) (ht : t ∈ Icc a b) :=
    sqrt_control (h t ht) (he t ht)
      ((neg_le_neg_iff.mp (down ha ht ht.1)).trans (h a ha).small_n.2.le)
  have h₁ : MonotoneOn (fun s => L*g s + W s) (Icc a b) := by
    apply increasing
    intro t ht
    obtain ⟨d, hd, hj⟩ := jet t ht
    refine ⟨_, (((h t ht).hg.const_mul L).add hd), ?_⟩
    unfold L
    linarith [(abs_le.mp hj).1]
  have h₂ : MonotoneOn (fun s => L*g s - W s) (Icc a b) := by
    apply increasing
    intro t ht
    obtain ⟨d, hd, hj⟩ := jet t ht
    exact ⟨_, (((h t ht).hg.const_mul L).sub hd), sub_nonneg.mpr (abs_le.mp hj).2⟩
  change |W b - W a| ≤ L * (g b-g a)
  rw [abs_le]
  constructor <;> linarith [h₁ ha hb hab, h₂ ha hb hab]

end
end Tidal.Turn
