import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

open Filter Metric Set
open scoped Topology

/-!
Transport of upper bounds for quadratic forms. Only the first jet of a
moving vector enters; neither an eigenvector selection nor an orthogonal
matrix flow is required. Time can run in either direction.
-/

namespace Tidal
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem scale_bound {q : V → ℝ} (hom : ∀ (r : ℝ) v, q (r • v) = r^2 * q v)
    {c : ℝ} (h : ∀ v, ‖v‖ = 1 → q v ≤ c) (x : V) : q x ≤ c * ‖x‖^2 := by
  by_cases hx : x = 0
  · simpa [hx] using le_of_eq (hom 0 x)
  have hne := norm_ne_zero_iff.mpr hx
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hne]
  have hc := mul_le_mul_of_nonneg_left (h _ hu) (sq_nonneg ‖x‖)
  rw [hom, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hne, one_pow, one_mul, mul_comm _ c] at hc
  exact hc

theorem transport [ProperSpace V] {a b : ℝ} {Q : ℝ → V → ℝ} {B : ℝ → ℝ}
    (hc : ContinuousOn (fun z : ℝ × V => Q z.1 z.2) (uIcc a b ×ˢ sphere 0 1))
    (hom : ∀ t (r : ℝ) v, Q t (r • v) = r^2 * Q t v)
    (hb : ContinuousOn B (uIcc a b))
    (hjet : ∀ t ∈ uIcc a b, ∀ v : V, ‖v‖ = 1 → ∃ (c : ℝ → V) (d r : ℝ),
        c t = v ∧ HasDerivAt (fun s => ‖c s‖ ^ 2) 0 t ∧
        HasDerivAt (fun s => Q s (c s)) d t ∧ HasDerivAt B r t ∧
        (t - a) * (d - r) ≤ 0)
    (ha : ∀ v, ‖v‖ = 1 → Q a v ≤ B a) : ∀ v, ‖v‖ = 1 → Q b v ≤ B b := by
  intro x hx
  by_contra! hbad
  let ε := (Q b x - B b) / ((b - a)^2 + 1)
  have he : 0 < ε := div_pos (sub_pos.mpr hbad) (by positivity)
  let D := fun s => B s + ε * (s - a)^2
  have hD : D b < Q b x := by
    have h : ε * ((b - a)^2 + 1) = Q b x - B b :=
      div_mul_cancel₀ _ (by positivity)
    unfold D
    linarith
  let U := uIcc a b ×ˢ sphere (0 : V) 1
  let f := fun z : ℝ × V => Q z.1 z.2 - D z.1
  have hf : ContinuousOn f U :=
    hc.sub ((hb.add (show Continuous (fun t => ε * (t - a)^2) by fun_prop).continuousOn).comp
      continuous_fst.continuousOn (fun _ h => h.1))
  have hu : (b, x) ∈ U := ⟨right_mem_uIcc, mem_sphere_zero_iff_norm.mpr hx⟩
  obtain ⟨⟨t,v⟩, ⟨ht,hv⟩, hm⟩ :=
    (isCompact_uIcc.prod (isCompact_sphere 0 1)).exists_isMaxOn ⟨_, hu⟩ hf
  have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  let M := Q t v - D t
  have hp : 0 < M := (sub_pos.mpr hD).trans_le (hm hu)
  have hne : t ≠ a := by
    intro eq
    have h : D t < Q t v := sub_pos.mp hp
    rw [eq] at h
    simp only [D, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h
    exact h.not_ge (ha v hv1)
  have upper (s : ℝ) (hs : s ∈ uIcc a b) (y : V) :
      Q s y ≤ (D s + M) * ‖y‖^2 := by
    apply scale_bound (hom s)
    intro z hz
    have h : Q s z - D s ≤ M := hm (show (s,z) ∈ U from ⟨hs, mem_sphere_zero_iff_norm.mpr hz⟩)
    linarith
  obtain ⟨c,d,r,hv',hn,hq,hr,hdr⟩ := hjet t ht v hv1
  have extremum : IsMaxOn (fun s => Q s (c s) - (D s + M) * ‖c s‖^2) (uIcc a b) t := by
    intro s hs
    change Q s (c s) - (D s + M) * ‖c s‖^2 ≤ Q t (c t) - (D t + M) * ‖c t‖^2
    rw [hv', hv1, one_pow, mul_one, show D t + M = Q t v by unfold M; ring, sub_self]
    exact sub_nonpos.mpr (upper s hs (c s))
  have hDt : HasDerivAt D (r + 2 * ε * (t - a)) t := by
    convert hr.add ((((hasDerivAt_id' t).sub_const a).pow 2).const_mul ε) using 1
    all_goals first | rfl | ring
  have H := extremum.localize.hasFDerivWithinAt_nonpos
    (hq.sub (((hDt.add_const M).mul hn))).hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset
      ((convex_uIcc a b).segment_subset ht left_mem_uIcc))
  change (a - t) * (d - ((r + 2 * ε * (t - a)) * ‖c t‖^2 + (D t + M) * 0)) ≤ 0 at H
  rw [hv', hv1] at H
  nlinarith [mul_pos he (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]

theorem drift [ProperSpace V] {a b K : ℝ} {Q : ℝ → V → ℝ} {e : ℝ → ℝ}
    (hc : ContinuousOn (fun z : ℝ × V => Q z.1 z.2) (uIcc a b ×ˢ sphere 0 1))
    (hom : ∀ t (r : ℝ) v, Q t (r • v) = r^2 * Q t v)
    (he : Continuous e)
    (hjet : ∀ t ∈ uIcc a b, ∀ v : V, ‖v‖ = 1 → ∃ (c : ℝ → V) (d : ℝ),
        c t = v ∧ HasDerivAt (fun s => ‖c s‖ ^ 2) 0 t ∧
        HasDerivAt (fun s => Q s (c s)) d t ∧ |d| ≤ e t)
    (ha : ∀ v, ‖v‖ = 1 → Q a v ≤ K) :
    ∀ v, ‖v‖ = 1 → Q b v ≤ K + |∫ s in a..b, e s| := by
  let ε : ℝ := if a ≤ b then 1 else -1
  let R := fun t => ∫ s in a..t, e s
  let B := fun t => K + ε * R t
  have hr (t : ℝ) : HasDerivAt B (ε * e t) t :=
    ((intervalIntegral.integral_hasDerivAt_right (a := a) (b := t) (he.intervalIntegrable _ _)
      he.aestronglyMeasurable.stronglyMeasurableAtFilter he.continuousAt).const_mul ε).const_add K
  have hb : B b ≤ K + |R b| := by
    unfold B ε
    split
    · simpa using le_abs_self (R b)
    · simpa using neg_le_abs (R b)
  intro v hv
  refine le_trans (b := B b) ?_ hb
  have hbc : Continuous B := continuous_iff_continuousAt.mpr (fun t => (hr t).continuousAt)
  refine transport hc hom hbc.continuousOn ?_ ?_ v hv
  · intro t ht w hw
    obtain ⟨c, d, hw', hn, hq, hd⟩ := hjet t ht w hw
    refine ⟨c, d, ε * e t, hw', hn, hq, hr t, ?_⟩
    rw [abs_le] at hd
    by_cases hab : a ≤ b
    · rw [uIcc_of_le hab] at ht
      rw [show ε = 1 from if_pos hab, one_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1) (sub_nonpos.mpr hd.2)
    · rw [uIcc_of_ge (not_le.mp hab).le] at ht
      rw [show ε = -1 from if_neg hab, neg_one_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2) (sub_nonneg.mpr hd.1)
  · simpa [B, R] using ha

end
end Tidal
