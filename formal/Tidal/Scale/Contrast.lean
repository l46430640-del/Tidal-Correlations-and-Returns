import Tidal.Pattern.Target

open Set Filter Topology Real
namespace Tidal.Scale
noncomputable section
open BianchiIX Entropy Deviation
open scoped Classical

/-! Fix two base rates. A single large digit in one record,
bracketed by runs of ones in both, forces a substantial disparity
of scales at one end of the block. -/

variable {x y : ℝ} {n k : ℕ}

theorem cylinder_digits (hx : Point x) (u : ℕ → ℕ+)
    (h : gaussMap^[n] x ∈ cyl (gaussCode u) k) :
    ∀ j < k, digit x (n+j) = (u j : ℕ) := by
  intro j hj
  have ht := hx.iter n
  have hs : digit x (n+j) = digit (gaussMap^[n] x) j := by
    rw [digit,digit,add_comm n,Function.iterate_add_apply]
  rw [hs,Streak.matching ht (Pattern.code_point u) (same_word.mpr (ht.eq_word h)) hj,digit_code]

theorem paired_words (hx : Point x) (hy : Point y) (h : Paired x y) (u v : ℕ → ℕ+) (k : ℕ) :
    ∃ᶠ n in atTop, (∀ j < k, digit x (n+j) = (u j : ℕ)) ∧
      (∀ j < k, digit y (n+j) = (v j : ℕ)) := by
  let P n := gaussMap^[n] x ∈ cyl (gaussCode u) k ∧ gaussMap^[n] y ∈ cyl (gaussCode v) k
  let a := word (gaussCode u) k
  let b := word (gaussCode v) k
  have ht : Tendsto (Letter.together P P) atTop (𝓝 (gaussMass k a * gaussMass k b)) := by
    refine (h.2.2 0 0 a.val b.val).congr fun N => ?_
    simp only [freq,Letter.together,P,and_self,div_eq_mul_inv,mul_comm (N:ℝ)⁻¹]
    rfl
  have hd : Letter.Span.frequencyAtLeast P (gaussMass k a * gaussMass k b) :=
    fun _ hh => ht.eventually_const_lt hh
  exact (hd.often (mul_pos (mass_pos _) (mass_pos _))).mono fun _ hn =>
    ⟨cylinder_digits hx _ hn.1,cylinder_digits hy _ hn.2⟩

private theorem slow (hx : Point x) (h : ∀ j < k, digit x (n+j) = 1) :
    Q x (n+k) ≤ 2^k*Q x n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := (Q_step x (n+k)).2
    have he : (digits x (n+k) : ℝ) = 1 := by
      exact_mod_cast (hx.nat_digit _).trans (h k k.lt_succ_self)
    rw [he] at ht
    rw [pow_succ,← add_assoc]
    linarith only [ht,ih fun j hj => h j (by omega)]

private theorem jump (hx : Point x) (n : ℕ) : (digit x n:ℝ)*Q x n ≤ Q x (n+1) := by
  have he : (digit x n : ℝ) = (digits x n : ℝ) := by exact_mod_cast (hx.nat_digit n).symm
  rw [he,Q,Q,gaussDenoms]
  exact le_add_of_nonneg_right (gaussDenoms_bounds ..).2.1

/-- At n the first record is more sensitive than the second will
be even k+4 digits later. The non-two anchors fix bit decisions. -/
def Contrast (x y : ℝ) (k n : ℕ) :=
  digit x n = 1 ∧ digit x (n+1) = 1 ∧ digit y (n+k+1) = 1 ∧
    4*Q y (n+(k+4)) ≤ Q x n

theorem contrast (hx : Point x) (hy : Point y) (h : Paired x y) (k : ℕ) :
    ∃ᶠ n in atTop, Contrast x y k n ∨ Contrast y x k n := by
  let m := k+4
  let r := 2*m+1
  obtain ⟨a,ha⟩ := exists_nat_gt (16*(2:ℝ)^r)
  have hp : 0 < a := Nat.cast_pos (α := ℝ) |>.mp (lt_trans (by positivity) ha)
  let u (j : ℕ) : ℕ+ := if j = m then ⟨a,hp⟩ else 1
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n,hn,hu,hv⟩ := frequently_atTop.mp (paired_words hx hy h u (fun _ => 1) r) N
  have h₀ (j : ℕ) (hj : j < r) : digit y (n+j) = 1 := hv j hj
  have h₁ (j : ℕ) (hj : j < r) (hk : j ≠ m) : digit x (n+j) = 1 := by
    rw [hu j hj]; simp [u,hk]
  by_cases he : 4*Q x (n+m) ≤ Q y n
  · refine ⟨n,hn,.inr ⟨?_,h₀ 1 (by omega),?_,he⟩⟩
    · exact h₀ 0 (by omega)
    rw [add_assoc]
    exact h₁ _ (by omega) (by omega)
  refine ⟨n+m+1,by omega,.inl ⟨?_,?_,?_,?_⟩⟩
  · rw [add_assoc]; exact h₁ _ (by omega) (by omega)
  · rw [add_assoc,add_assoc]; exact h₁ _ (by omega) (by omega)
  · simp only [add_assoc]; exact h₀ _ (by omega)
  have hd : digit x (n+m) = a := by rw [hu m (by omega)]; simp [u]
  have hl := jump hx (n+m)
  rw [hd] at hl
  rw [show n+m+1+(k+4) = n+r by omega]
  linarith only [hl,slow hy h₀,mul_le_mul_of_nonneg_left (lt_of_not_ge he).le
    (show 0 ≤ (2:ℝ)^r by positivity),mul_lt_mul_of_pos_right ha (Q_pos x (n+m))]

end
end Tidal.Scale
