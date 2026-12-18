import Tidal.Phase.Shadow

open Set Filter Topology BianchiIX
namespace Tidal.Shadow
noncomputable section
open Turn

/-! A nonlinear comparison along two measured sequences. The difference
of corrections obeys a nonexpanding recursion, even when arbitrarily
many successive passages belong to a single era. -/

theorem weight (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ w x y ∧ w x y ≤ 1 := by
  unfold w
  exact ⟨by positivity, (div_le_one (by positivity)).mpr
    (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))⟩

theorem weight_lip {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |w x y - w u v| ≤ |x-u| + |y-v| := by
  have h (x y u : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) :
      |w x y - w u y| ≤ |x-u| := by
    rw [show w x y - w u y = (u-x)/((1+x)*(1+u)*(1+y)) by unfold w; field_simp; ring,
      abs_div,abs_of_pos (by positivity : 0 < (1+x)*(1+u)*(1+y)), abs_sub_comm]
    apply div_le_self (abs_nonneg _)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)) (by linarith)
  refine (abs_sub_le _ (w u y) _).trans (add_le_add (h x y u hx hy hu) ?_)
  simpa only [w,mul_comm] using h y u v hy hu hv

theorem four {r s x y u v : ℝ} (hr : r ≤ 1/2 ↔ s ≤ 1/2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |(inv r x - inv r u) - (inv s y - inv s v)| ≤
      |(x-u) - (y-v)| + (|x-u| + |y-v|) * |u-v| := by
  have he : inv s = inv r := by unfold inv; simp_rw [hr]
  rw [he, show inv r x - inv r u - (inv r y - inv r v) =
    inv r x-inv r y-(inv r u-inv r v) by ring, slope_inv _ hx hy,slope_inv _ hu hv,← mul_sub,abs_mul]
  have hs : |if r ≤ 1/2 then (1:ℝ) else -1| = 1 := by split <;> norm_num
  rw [hs, one_mul, show w x y * (x-y) - w u v * (u-v) =
    w x y * ((x-u)-(y-v)) + (w x y - w u v) * (u-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (weight _ _ hx hy).1]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (weight _ _ hx hy).2)
    (mul_le_mul_of_nonneg_right (weight_lip hx hy hu hv) (abs_nonneg _))

def stepCost (r s : ℕ → ℝ) (i : ℕ) :=
  |defect r i - defect s i| +
  (|correction r (i+1)| + |defect r i| + (|correction s (i+1)| + |defect s i|)) *
    |kasner (r i) - kasner (s i)|

theorem step_compare {r s : ℕ → ℝ} {i : ℕ} (hr : r i ∈ Ioo (0:ℝ) 1)
    (hs : s i ∈ Ioo (0:ℝ) 1) (hb : r i ≤ 1/2 ↔ s i ≤ 1/2) :
    |correction r i - correction s i| ≤
      |correction r (i+1) - correction s (i+1)| + stepCost r s i := by
  let U (p : ℕ → ℝ) := phase p (i+1) - kasner (p i)
  have hu (p : ℕ → ℝ) : U p = correction p (i+1) + defect p i := by
    unfold U correction defect
    ring
  have hc (p : ℕ → ℝ) : |U p| ≤ |correction p (i+1)| + |defect p i| := by
    rw [hu]
    exact abs_add_le _ _
  have hh : |U r - U s| ≤
      |correction r (i+1) - correction s (i+1)| + |defect r i - defect s i| := by
    rw [hu,hu,add_sub_add_comm]
    exact abs_add_le _ _
  have hd := four hb (closed r (i+1)).1 (closed s (i+1)).1
    (invert hr).1.1.le (invert hs).1.1.le
  rw [← recurrence,← recurrence,(invert hr).2,(invert hs).2] at hd
  refine hd.trans ?_
  unfold stepCost
  rw [← add_assoc]
  exact add_le_add hh (mul_le_mul_of_nonneg_right (add_le_add (hc _) (hc _)) (abs_nonneg _))

/-- On each step use either two value bounds, or a comparison on a
common branch. There is no derivative of an itinerary or its prefixes. -/
theorem compare {r s B : ℕ → ℝ}
    (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) (hs : ∀ i, s i ∈ Ioo (0:ℝ) 1)
    (hc : Tendsto (correction r) atTop (𝓝 0)) (hd : Tendsto (correction s) atTop (𝓝 0))
    (hn : ∀ i, 0 ≤ B i)
    (h : ∀ i, |correction r i| + |correction s i| ≤ B i ∨
      (r i ≤ 1/2 ↔ s i ≤ 1/2) ∧ stepCost r s i + B (i+1) ≤ B i) :
    |correction r 0 - correction s 0| ≤ B 0 := by
  let U (i : ℕ) := |correction r i - correction s i|
  by_contra! h0
  have hb : ∀ i, U 0 - B 0 ≤ U i - B i := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rcases h i with hl | ⟨he,he'⟩
      · have hh : U i ≤ B i := (abs_sub ..).trans hl
        change B 0 < U 0 at h0
        linarith
      have hh : U i ≤ U (i+1) + stepCost r s i := step_compare (hr _) (hs _) he
      linarith
  have ht : Tendsto U atTop (𝓝 0) := by simpa [U] using (hc.sub hd).abs
  have hu := ge_of_tendsto ht (Eventually.of_forall fun i =>
    (hb i).trans (sub_le_self _ (hn i)))
  exact h0.not_ge (sub_nonpos.mp hu)

/-- Measured section coordinates with small Lipschitz corrections
inherit a lower metric bound, including on disconnected sets. -/
theorem lower {r s : ℕ → ℝ} {a b L K : ℝ} (hk : K < L)
    (hr : L * |a-b| ≤ |r 0-s 0|)
    (hc : |correction r 0 - correction s 0| ≤ K * |a-b|) :
    |a-b| ≤ (L-K)⁻¹ * |phase r 0-phase s 0| := by
  rw [← div_eq_inv_mul,le_div_iff₀' (sub_pos.mpr hk)]
  have he : r 0-s 0 = phase r 0 - phase s 0 - (correction r 0 - correction s 0) := by
    unfold correction
    ring
  linarith only [hr,hc, (show |r 0-s 0| ≤ _ from he.symm ▸
    abs_sub (phase r 0 - phase s 0) (correction r 0 - correction s 0))]

end
end Tidal.Shadow
