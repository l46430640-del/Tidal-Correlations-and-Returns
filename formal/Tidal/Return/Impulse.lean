import Tidal.Return.Orbit
open Set
namespace Tidal.Turn
noncomputable section

/-!
A smooth majorant for the integrated error over an entire turn. Write
d = (v/(2 A(a)))^2, z = 4 d C/A and B = 2 + log(1+z). Then
              (-P B)' ≥ 4 d A C
on the whole arc, without partitioning it at the turn.
-/

structure ArcAt (P A C n F g : ℝ → ℝ) (t : ℝ) : Prop extends FlightAt P A C n F g t where
  hc : HasDerivAt C ((-P t - n t) * C t) t
  cpos : 0 < C t
  npos : 0 < n t

variable {P A C n F g : ℝ → ℝ} {a b t d v w : ℝ}

theorem ArcAt.apos (h : ArcAt P A C n F g t) : 0 < A t := h.cpos.trans_le h.wall.2

theorem increasing {f : ℝ → ℝ}
    (h : ∀ t ∈ Icc a b, ∃ r, HasDerivAt f r t ∧ 0 ≤ r) : MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
  · intro x hx
    obtain ⟨_, hf, _⟩ := h x hx
    exact hf.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨_, hf, _⟩ := h x (interior_subset hx)
    exact hf.differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨_, hf, hr⟩ := h x (interior_subset hx)
    rwa [hf.deriv]

def energy (P A C : ℝ → ℝ) (t : ℝ) := P t ^ 2 + (A t - C t)^2

theorem raw_energy_deriv (hp : HasDerivAt P (C t^2-A t^2) t)
    (ha : HasDerivAt A ((P t-n t)*A t) t) (hc : HasDerivAt C ((-P t-n t)*C t) t) :
    HasDerivAt (energy P A C) (-2*n t*(A t-C t)^2) t := by
  convert (hp.pow 2).add ((ha.sub hc).pow 2) using 1
  all_goals first | rfl | (simp only [Pi.sub_apply]; ring)

theorem energy_deriv (h : ArcAt P A C n F g t) :
    HasDerivAt (energy P A C) (-2*n t*(A t-C t)^2) t :=
  raw_energy_deriv h.hp h.ha h.hc

theorem energy_control (h : ∀ t ∈ Icc a b, ArcAt P A C n F g t)
    (ha : 4*d*A a*C a ≤ energy P A C a) (ht : t ∈ Icc a b) :
    4*d*A t*C t ≤ energy P A C t ∧ energy P A C t ≤ energy P A C a := by
  have inc : MonotoneOn (fun x => energy P A C x / (A x * C x)) (Icc a b) := by
    apply increasing
    intro s hs
    have hn := h s hs
    have hp := mul_pos hn.apos hn.cpos
    refine ⟨_, (energy_deriv hn).div (hn.ha.mul hn.hc) hp.ne', ?_⟩
    apply div_nonneg _ (sq_nonneg _)
    unfold energy
    linarith [mul_nonneg (mul_nonneg hn.npos.le hp.le) (sq_nonneg (P s))]
  have dec : MonotoneOn (fun x => -energy P A C x) (Icc a b) := by
    apply increasing
    intro s hs
    have hn := h s hs
    refine ⟨_, (energy_deriv hn).neg, ?_⟩
    linarith [mul_nonneg hn.npos.le (sq_nonneg (A s - C s))]
  have h0 : a ∈ Icc a b := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hx := h a h0
  have hy := h t ht
  have hd : 4*d ≤ energy P A C a / (A a * C a) := by
    rw [le_div_iff₀ (mul_pos hx.apos hx.cpos)]
    simpa only [mul_assoc] using ha
  have hu := (le_div_iff₀ (mul_pos hy.apos hy.cpos)).mp (hd.trans (inc h0 ht ht.1))
  exact ⟨by simpa only [mul_assoc] using hu, neg_le_neg_iff.mp (dec h0 ht ht.1)⟩

private theorem weight_le {p A C z : ℝ} (hc : 0 ≤ C) (hA : C ≤ A)
    (hz : 0 ≤ z) (hl : 4*C ≤ z*A) (he : z*A^2 ≤ p^2+(A-C)^2) :
    z*A^2 ≤ (A^2-C^2)*(2+Real.log (1+z)) + 2*z/(1+z)*p^2 := by
  have hm : 0 ≤ A^2-C^2 := by nlinarith
  have hlog := mul_nonneg hm (Real.log_nonneg (show 1 ≤ 1+z by linarith))
  rcases le_total 1 z with high | low
  · have hh : 1 ≤ 2*z/(1+z) := (le_div_iff₀ (by linarith : 0 < 1+z)).mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg p), mul_nonneg hc (sub_nonneg.mpr hA)]
  · have ha := hc.trans hA
    have h4 : 4*C ≤ A := hl.trans (by simpa using mul_le_mul_of_nonneg_right low ha)
    have hsmall : z*A^2 ≤ A^2 := by simpa using mul_le_mul_of_nonneg_right low (sq_nonneg A)
    nlinarith [mul_nonneg (show 0 ≤ 2*z/(1+z) by positivity) (sq_nonneg p)]

def weight (d : ℝ) (A C : ℝ → ℝ) (t : ℝ) := 2 + Real.log (1 + 4*d*C t / A t)

theorem majorant (h : ArcAt P A C n F g t) (hd : 1 ≤ d)
    (he : 4*d*A t*C t ≤ energy P A C t) :
    ∃ r, HasDerivAt (fun s => -P s * weight d A C s) r t ∧ 4*d*(A t*C t) ≤ r := by
  let Z := fun s => 4*d*C s / A s
  have hA := h.apos
  have hC := h.cpos
  have hZ : 0 ≤ Z t := by
    unfold Z
    have : 0 < d := by linarith
    positivity
  have hz : HasDerivAt Z (-2*P t * Z t) t := by
    convert (h.hc.const_mul (4*d)).div h.ha hA.ne' using 1
    all_goals first | rfl | (unfold Z; field_simp; ring)
  have hb : HasDerivAt (weight d A C) ((-2*P t*Z t)/(1+Z t)) t :=
    ((hz.const_add 1).log (show 1+Z t ≠ 0 by linarith)).const_add 2
  refine ⟨_, h.hp.neg.mul hb, ?_⟩
  have id : Z t*A t = 4*d*C t := div_mul_cancel₀ _ hA.ne'
  have eq : Z t*A t^2 = 4*d*(A t*C t) := by linarith [congrArg (fun q => q*A t) id]
  have hm := weight_le (p := P t) hC.le h.wall.2 hZ
    (by linarith [mul_le_mul_of_nonneg_right hd hC.le])
    (by rw [eq]; simpa only [energy, mul_assoc] using he)
  have hp : -P t * ((-2*P t*Z t)/(1+Z t)) = 2*Z t/(1+Z t)*(P t)^2 := by ring
  change 4*d*(A t*C t) ≤ -(C t^2-A t^2)*(2+Real.log (1+Z t)) +
    -P t * ((-2*P t*Z t)/(1+Z t))
  linarith

theorem impulse_bound (hab : a ≤ b) (J : ℝ → ℝ)
    (hJ : ∀ t ∈ Icc a b, ∃ r, HasDerivAt J r t ∧ r ≤ A t*C t)
    (h : ∀ t ∈ Icc a b, ArcAt P A C n F g t) (hd : 1 ≤ d)
    (ha : 4*d*A a*C a ≤ energy P A C a)
    (ha' : A a = C a) (hb' : A b = C b) (hp : P a = v) (hw : P b = -w) :
    4*d*(J b - J a) ≤ (2+Real.log (1+4*d))*(v+w) := by
  have inc : MonotoneOn (fun s => -P s * weight d A C s - 4*d*J s) (Icc a b) := by
    apply increasing
    intro t ht
    obtain ⟨r, h1, h2⟩ := majorant (h t ht) hd (energy_control h ha ht).1
    obtain ⟨y, hy, hy'⟩ := hJ t ht
    refine ⟨_, h1.sub (hy.const_mul (4*d)), sub_nonneg.mpr ?_⟩
    exact (mul_le_mul_of_nonneg_left hy' (by linarith : 0 ≤ 4*d)).trans h2
  have hz (s : ℝ) (hs : s ∈ Icc a b) (hh : A s = C s) :
      weight d A C s = 2+Real.log (1+4*d) := by
    rw [weight, hh, mul_div_cancel_right₀ _ (h s hs).cpos.ne']
  have ha0 := left_mem_Icc.mpr hab
  have hb0 := right_mem_Icc.mpr hab
  have hh := inc ha0 hb0 hab
  simp only [hp, hw, neg_neg, hz a ha0 ha', hz b hb0 hb'] at hh
  linarith

theorem impulse (hab : a ≤ b) (hA : Continuous A) (hC : Continuous C)
    (h : ∀ t ∈ Icc a b, ArcAt P A C n F g t) (hd : 1 ≤ d)
    (ha : 4*d*A a*C a ≤ energy P A C a)
    (ha' : A a = C a) (hb' : A b = C b) (hp : P a = v) (hw : P b = -w) :
    4*d*(∫ s in a..b, A s*C s) ≤ (2+Real.log (1+4*d))*(v+w) := by
  have estimate := impulse_bound hab (fun t => ∫ s in a..t, A s*C s)
    (fun t _ => ⟨_, intervalIntegral.integral_hasDerivAt_right ((hA.mul hC).intervalIntegrable _ _)
      (hA.mul hC).aestronglyMeasurable.stronglyMeasurableAtFilter (hA.mul hC).continuousAt, le_rfl⟩)
    h hd ha ha' hb' hp hw
  simpa using estimate

end
end Tidal.Turn
