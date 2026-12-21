import Tidal.Landing.Series

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Landing
noncomputable section
open scoped NNReal

open Real Turn Shadow Pulse
variable {a : Train} {i : ℕ} {C r κ : ℝ} {j : ℕ → ℕ} {x y : ℕ → ℝ}
namespace Series
variable (h : Series a j C r)
include h

theorem thin (κ : ℝ) :
    Tendsto (fun l => width a κ (j l) / a.v (j l)) atTop (𝓝 0) := by
  have hb := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (h.time.atTop_div_const two_pos)).const_mul (4*exp (κ/2))
  rw [mul_zero] at hb
  refine squeeze_zero' (.of_forall fun _ => div_nonneg (exp_pos _).le
    (a.vpos _).le) (.of_forall fun l => ?_) hb
  let i := j l
  have he : 4*exp (κ/2)*((a.T i/2)^2*exp (-(a.T i/2))) = width a κ i * a.T i^2 := by
    rw [width,sub_div,sub_eq_add_neg,exp_add]; ring
  change width a κ i / a.v i ≤ 4*exp (κ/2)*((a.T i/2)^2*exp (-(a.T i/2)))
  rw [he,div_le_iff₀ (a.vpos i)]
  linarith only [mul_le_mul_of_nonneg_left (h.late.speed i)
    (show 0 ≤ width a κ i from (exp_pos _).le)]

theorem area : Tendsto (fun l => a.o.R (a.z (j l)) / a.v (j l)) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => div_nonneg (a.o.rpos (a.starts _)).le
    (a.vpos _).le) (.of_forall fun l => ?_) (h.thin 0)
  rw [div_le_div_iff_of_pos_right (a.vpos _),← a.o.area_eq (a.starts _),width,exp_le_exp]
  change -a.T (j l) ≤ _
  linarith only [(h.late.sizes (j l)).1]

theorem find (κ : ℝ) : ∃ x y : ℕ → ℝ, ∀ᶠ l in atTop, Cuts a κ (j l) (x l) (y l) := by
  have he : ∀ᶠ l in atTop, ∃ x y, Cuts a κ (j l) x y := by
    filter_upwards [h.time.eventually (eventually_ge_atTop (-κ)),
      (h.thin κ).eventually_lt h.return_speed (by linarith [h.short])] with l ht hw
    exact cuts (by linarith) ((div_lt_div_iff_of_pos_right (a.vpos _)).mp hw)
  choose x y hxy using (show ∀ l, ∃ x y,
      (∃ u v, Cuts a κ (j l) u v) → Cuts a κ (j l) x y from by
    intro l
    by_cases hh : ∃ u v, Cuts a κ (j l) u v
    · obtain ⟨u,v,hu⟩ := hh; exact ⟨u,v,fun _ => hu⟩
    · exact ⟨0,0,fun h => (hh h).elim⟩)
  exact ⟨x,y,he.mono fun _ hl => hxy _ hl⟩

theorem momentum (hp : ∀ᶠ l in atTop, OnLeg a κ (j l) (x l)) :
    Tendsto (fun l => inward a (j l) (x l)/a.v (j l)) atTop (𝓝 (1-r)) := by
  have ht := h.return_speed.sub (h.thin κ)
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht h.return_speed ?_ ?_
  · filter_upwards [hp] with l hl
    rw [← sub_div,div_le_div_iff_of_pos_right (a.vpos _)]
    exact hl.speed_bounds.1
  · exact hp.mono fun _ hl => div_le_div_of_nonneg_right hl.speed_bounds.2 (a.vpos _).le

theorem density (hp : ∀ᶠ l in atTop, OnLeg a κ (j l) (x l)) :
    Tendsto (fun l => 2*a.o.n (x l)/a.v (j l)) atTop (𝓝 r) := by
  have hs := h.short
  have ho : 0 < 1-r := by linarith
  have he : 0 < 1+(1-r) := by linarith
  have h₁ := h.return_speed.mul h.next
  rw [mul_div_cancel₀ _ ho.ne'] at h₁
  have h₂ := (((h.return_speed.pow 2).const_sub 1).add ((h.area.pow 2).div_const 2)).div
    ((h.momentum hp).const_add 1) he.ne'
  rw [show (1-(1-r)^2+0^2/2)/(1+(1-r)) = r by rw [div_eq_iff he.ne']; ring] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [hp] with l hl
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right (a.vpos _)]
    exact hl.lower
  · filter_upwards [hp] with l hl
    have hv := a.vpos (j l)
    simp only [Pi.div_apply]
    have hu : 0 ≤ inward a (j l) (x l) := by rw [hl.speed]; exact abs_nonneg _
    rw [le_div_iff₀ (by positivity)]
    field_simp
    linarith only [hl.upper]

theorem ratio (hp : ∀ᶠ l in atTop, OnLeg a κ (j l) (x l)) :
    Tendsto (fun l => |a.o.p (x l)| / a.o.n (x l)) atTop (𝓝 (2/r-2)) := by
  have ht := ((h.momentum hp).const_mul 2).div (h.density hp) h.pos.ne'
  rw [show 2*(1-r)/r = 2/r-2 by have := h.pos; field_simp] at ht
  apply ht.congr'
  filter_upwards [hp] with l hl
  have hv := a.vpos (j l)
  have hn := a.o.npos hl.active
  simp only [Pi.div_apply,hl.speed]
  field_simp

end Series

end
end Tidal.Landing
