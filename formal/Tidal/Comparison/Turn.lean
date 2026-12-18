import Tidal.Comparison.Rayleigh
import Tidal.Return.Orbit

/-!
The quadratic form of the radial turn. P is the signed momentum,
A and C are the two wall amplitudes A+ and A-, F is the square root of
the twist variable, and g = H - P/2. The estimate uses only 0 ≤ C ≤ A.
-/

open Set Metric
namespace Tidal.Turn
noncomputable section

abbrev V := EuclideanSpace ℝ (Fin 3)

theorem nsq (v : V) : ‖v‖^2 = (v 0)^2 + (v 1)^2 + (v 2)^2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

def q (P A n F g : ℝ) (v : V) : ℝ :=
  P * (-1/2) * v 0 ^ 2 + A * v 0 * v 1 + (P * (1/2) - n) * v 1 ^ 2 +
    F * v 1 * v 2 + (n - g) * v 2 ^ 2

theorem homogeneous (P A n F g r : ℝ) (v : V) :
    q P A n F g (r • v) = r ^ 2 * q P A n F g v := by
  simp [q]
  ring

def err (A C : ℝ) (v : V) : ℝ :=
  -(C ^ 2) / 2 * v 0 ^ 2 + C ^ 2 / 2 * v 1 ^ 2 + (C ^ 2 - A * C) * v 2 ^ 2

theorem err_le {A C : ℝ} (h : 0 ≤ C ∧ C ≤ A) (v : V) (hv : ‖v‖ = 1) :
    |err A C v| ≤ A * C := by
  have he : C ^ 2 ≤ A * C := by nlinarith [mul_le_mul_of_nonneg_right h.2 h.1]
  have h0 := sq_nonneg C
  have h1 : A * C = A * C * ((v 0)^2 + (v 1)^2 + (v 2)^2) := by rw [← nsq, hv]; ring
  have hl : -(A * C) ≤ -(C^2) / 2 := by linarith
  have hu : C^2 / 2 ≤ A * C := by linarith
  have h2 : -(A * C) ≤ C^2 - A*C := by linarith
  unfold err
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (v 0)),
      mul_le_mul_of_nonneg_right (show -(A*C) ≤ C^2 / 2 by linarith) (sq_nonneg (v 1)),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg (v 2))]
  · linarith [mul_le_mul_of_nonneg_right (show -(C^2)/2 ≤ A*C by linarith) (sq_nonneg (v 0)),
      mul_le_mul_of_nonneg_right hu (sq_nonneg (v 1)),
      mul_le_mul_of_nonneg_right (show C^2 - A*C ≤ A*C by linarith) (sq_nonneg (v 2))]

variable {P A C n F g : ℝ → ℝ} {a b t K : ℝ}

-- The affine curve has instantaneous velocity given by the skew part.
theorem tangent (h : FlightAt P A C n F g t) (v : V) :
    ∃ c : ℝ → V, c t = v ∧ HasDerivAt (fun s => ‖c s‖ ^ 2) 0 t ∧
      HasDerivAt (fun s => q (P s) (A s) (n s) (F s) (g s) (c s)) (err (A t) (C t) v) t := by
  let u := A t * v 1 / 2
  let w := (F t * v 2 - A t * v 0) / 2
  let r := -F t * v 1 / 2
  let x := fun s => v 0 + (s - t) * u
  let y := fun s => v 1 + (s - t) * w
  let z := fun s => v 2 + (s - t) * r
  have hx : HasDerivAt x u t := by
    simpa only [one_mul] using ((((hasDerivAt_id' t).sub_const t).mul_const u).const_add (v 0))
  have hy : HasDerivAt y w t := by
    simpa only [one_mul] using ((((hasDerivAt_id' t).sub_const t).mul_const w).const_add (v 1))
  have hz : HasDerivAt z r t := by
    simpa only [one_mul] using ((((hasDerivAt_id' t).sub_const t).mul_const r).const_add (v 2))
  refine ⟨fun s => !₂[x s, y s, z s], ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [x, y, z]
  · simp_rw [nsq]
    convert ((hx.pow 2).add (hy.pow 2)).add (hz.pow 2) using 1
    all_goals first | rfl | (simp [x, y, z, u, w, r]; ring)
  · have hd := (((((h.hp.mul_const (-1/2)).mul (hx.pow 2)).add ((h.ha.mul hx).mul hy)).add
        (((h.hp.mul_const (1/2)).sub h.hn).mul (hy.pow 2))).add ((h.hf.mul hy).mul hz)).add
        ((h.hn.sub h.hg).mul (hz.pow 2))
    convert hd using 1
    all_goals first | rfl | (simp [x, y, z, u, w, r, err]; ring)

theorem compare (hP : Continuous P) (hA : Continuous A) (hC : Continuous C) (hn : Continuous n)
    (hF : Continuous F) (hg : Continuous g)
    (h : ∀ t ∈ uIcc a b, FlightAt P A C n F g t)
    (ha : ∀ v, ‖v‖ = 1 → q (P a) (A a) (n a) (F a) (g a) v ≤ K) :
    ∀ v, ‖v‖ = 1 → q (P b) (A b) (n b) (F b) (g b) v ≤
      K + |∫ s in a..b, A s * C s| := by
  apply drift (Q := fun t => q (P t) (A t) (n t) (F t) (g t)) _
    (fun _ => homogeneous _ _ _ _ _) (hA.mul hC) _ ha
  · unfold q
    fun_prop
  · intro t ht v hv
    obtain ⟨c, hc, hn', hq⟩ := tangent (h t ht) v
    exact ⟨c, _, hc, hn', hq, err_le (h t ht).wall v hv⟩

end
end Tidal.Turn
