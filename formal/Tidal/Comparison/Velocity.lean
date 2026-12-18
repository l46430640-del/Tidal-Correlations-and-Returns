import Tidal.Comparison.Turn

/-!
At each zero the coupling to the first coordinate is off diagonal.
Completing a square makes its cost quadratic in the wall amplitude.
-/

open Set
namespace Tidal.Turn
noncomputable section

def beta (H v : ℝ) : ℝ := (H - Real.sqrt (H ^ 2 - v ^ 2)) / 2

-- Eliminating the lower 2 by 2 block without diagonalizing it.
private theorem block_le {n m F : ℝ} (hn : 0 < n) (h : F^2 ≤ 4*n*m) (y z : ℝ) :
    F * y * z ≤ n * y^2 + m * z^2 := by
  apply le_of_mul_le_mul_left _ hn
  linarith [sq_nonneg (2*n*y - F*z), mul_le_mul_of_nonneg_right h (sq_nonneg z)]

private theorem coupling {v : ℝ} (hv : 0 < v) (A x y : ℝ) :
    A * x * y ≤ v * x^2 + A^2/(4*v) * y^2 := by
  have h : A^2/(4*v) * (4*v) = A^2 := div_mul_cancel₀ _ (by positivity)
  apply le_of_mul_le_mul_left _ hv
  linarith [sq_nonneg (2*v*x-A*y), congrArg (fun t => t * y^2) h]

variable {P A C n F g : ℝ → ℝ} {a b v w : ℝ}

private theorem beta_eq {n F g : ℝ} (hv : 0 < v) (h : Zero v n F g) :
    let β := beta (g+v/2) v
    2*β ≤ v ∧ 0 < n - β ∧ 4*(n-β)*(g+v/2-n-β) = F^2 := by
  let H := g+v/2
  have he : 4*n*(H-n) = v^2 + F^2 := h.energy
  have hp : v < H := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ n from h.hn.le)
    linarith [sq_nonneg (2*n-v), sq_pos_of_pos h.hF]
  let s := Real.sqrt (H^2 - v^2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = H^2 - v^2 := Real.sq_sqrt (by nlinarith)
  have hz : H-2*n < s := by
    nlinarith [sq_pos_of_pos h.hF]
  change 2 * ((H-s)/2) ≤ v ∧ 0 < n - (H-s)/2 ∧
    4*(n-(H-s)/2)*(H-n-(H-s)/2) = F^2
  refine ⟨?_, by linarith, by linarith⟩
  nlinarith [mul_pos hv (sub_pos.mpr hp)]

private theorem depart {n F g : ℝ} (hv : 0 < v) (h : Zero v n F g) (A : ℝ) :
    let m := v/2 - beta (g+v/2) v
    (∀ x, ‖x‖ = 1 → q v A n F g x ≤ m + A^2/(2*v)) ∧
    (∀ K : ℝ, (∀ x, ‖x‖ = 1 → q v A n F g x ≤ K) → m ≤ K) := by
  let β := beta (g+v/2) v
  obtain ⟨hβ, hn, he⟩ := beta_eq hv h
  change 2*β ≤ v at hβ
  change 0 < n-β at hn
  change 4*(n-β)*(g+v/2-n-β) = F^2 at he
  change (∀ x, ‖x‖ = 1 → q v A n F g x ≤ v/2 - β + A^2/(2*v)) ∧ _
  constructor
  · intro x hx
    have hs := nsq x
    rw [hx, one_pow] at hs
    have hc := coupling (half_pos hv) A (x 0) (x 1)
    rw [show 4*(v/2) = 2*v by ring] at hc
    have hu := block_le hn he.symm.le (x 1) (x 2)
    have h1 : (x 1)^2 ≤ 1 := by linarith [sq_nonneg (x 0), sq_nonneg (x 2)]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ A^2/(2*v) by positivity)
    unfold q
    linarith [mul_le_mul_of_nonneg_right hβ (sq_nonneg (x 0)),
      congrArg (fun r => (v/2-β)*r) hs]
  · intro K hk
    let x : V := !₂[0, F, 2*(n-β)]
    have hq : q v A n F g x = (v/2 - β) * ‖x‖^2 := by
      rw [nsq]
      simp [x, q]
      linarith [congrArg (fun r => r*(n-β)) he]
    have hpos : 0 < ‖x‖^2 := by
      rw [nsq]
      simp [x]
      have := h.hF
      positivity
    have hmax := scale_bound (homogeneous v A n F g) hk x
    rw [hq] at hmax
    exact le_of_mul_le_mul_right hmax hpos

private theorem arrive {n F g : ℝ} (hw : 0 < w) (h : Zero (-w) n F g) (A : ℝ) :
    (∀ x, ‖x‖ = 1 → q (-w) A n F g x ≤ w/2 + A^2/(4*w)) ∧
    (∀ K : ℝ, (∀ x, ‖x‖ = 1 → q (-w) A n F g x ≤ K) → w/2 ≤ K) := by
  constructor
  · intro x hx
    have hs := nsq x
    rw [hx, one_pow] at hs
    have hc := coupling hw A (x 1) (x 0)
    have hu := block_le h.hn (show F^2 ≤ 4*n*(g+ -w/2-n) by
      rw [h.energy]; linarith [sq_nonneg (-w)]) (x 1) (x 2)
    have h1 : (x 0)^2 ≤ 1 := by linarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ A^2/(4*w) by positivity)
    unfold q
    linarith [mul_nonneg hw.le (sq_nonneg (x 2)), congrArg (fun r => w/2*r) hs]
  · intro K hk
    let x : V := !₂[1,0,0]
    have ht := scale_bound (homogeneous (-w) A n F g) hk x
    rw [nsq] at ht
    simp [x, q] at ht
    linarith

/-- A two-sided speed estimate; the two endpoint costs are second order. -/
theorem speed (hP : Continuous P) (hA : Continuous A) (hC : Continuous C) (hn : Continuous n)
    (hF : Continuous F) (hg : Continuous g)
    (h : ∀ t ∈ uIcc a b, FlightAt P A C n F g t)
    (hv : 0 < v) (hw : 0 < w) (ha : P a = v) (hb : P b = -w)
    (hs : Zero v (n a) (F a) (g a)) (hh : Zero (-w) (n b) (F b) (g b)) :
    |w - (v - 2*beta (g a+v/2) v)| ≤ 2 * |∫ s in a..b, A s * C s| +
      max ((A a)^2 / v) ((A b)^2 / (2*w)) := by
  obtain ⟨ub, lb⟩ := depart hv hs (A a)
  obtain ⟨ub', lb'⟩ := arrive hw hh (A b)
  have fwd := compare hP hA hC hn hF hg h
    (K := v/2-beta (g a+v/2) v+(A a)^2/(2*v))
  have rev := compare hP hA hC hn hF hg (a := b) (b := a) (K := w/2+(A b)^2/(4*w))
    (by rwa [uIcc_comm])
  rw [ha, hb] at fwd rev
  have h1 := lb' _ (fwd ub)
  have h2 := lb _ (rev ub')
  rw [intervalIntegral.integral_symm, abs_neg] at h2
  have hu : (A a)^2/v = 2*((A a)^2/(2*v)) := by ring
  have hl : (A b)^2/(2*w) = 2*((A b)^2/(4*w)) := by ring
  rw [abs_le]
  constructor
  · linarith [le_max_right ((A a)^2 / v) ((A b)^2 / (2*w))]
  · linarith [le_max_left ((A a)^2 / v) ((A b)^2 / (2*w))]

end
end Tidal.Turn
