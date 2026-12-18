import Tidal.Calibration.Distance

open Set Filter Topology Real
namespace Tidal.Calibration
noncomputable section
open Tidal.Pencil
open scoped Classical

variable {q r E F P u η : ℝ}

theorem reciprocal (h : q ∈ Ioc (1:ℝ) 2) :
    q^2 ∈ Ioc (1:ℝ) 4 ∧ 2/3 ≤ q*(1/(q^2-1)) := by
  have hh := one_lt_pow₀ h.1 (two_ne_zero' ℕ)
  refine ⟨⟨hh,by nlinarith [h.2,h.1]⟩,?_⟩
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (sub_pos.mpr hh)]
  nlinarith [h.1,h.2]

/-- The magnitude at the negative-axis crossing changes by at
least eight units per unit change of q on a last pulse. -/
theorem slope (hq : q ∈ Ioc (1:ℝ) 2) (hr : r ∈ Ioc (1:ℝ) 2) :
    8*|q-r| ≤ |hit (q^2)-hit (r^2)| := by
  let x := 1/(q^2-1)
  let y := 1/(r^2-1)
  obtain ⟨hu,ha⟩ := reciprocal hq
  obtain ⟨hv,hb⟩ := reciprocal hr
  obtain ⟨hx,h₁,_⟩ := polynomial hu
  obtain ⟨hy,h₂,_⟩ := polynomial hv
  have hs : 4/9 ≤ (q+r)*x*y := by
    have hl : 0 ≤ x := by unfold x; linarith
    have hm : 0 ≤ y := by unfold y; linarith
    linarith only [mul_le_mul ha hy (by norm_num) (by linarith),
      mul_le_mul hb hx (by norm_num) (by linarith)]
  have hw : 18 ≤ 27/4*(x^2+x*y+y^2+2*(x+y)+1) := by
    change 1/3 ≤ x at hx
    change 1/3 ≤ y at hy
    nlinarith [mul_le_mul hx hy (by norm_num) (by linarith)]
  have he : 8 ≤ 27/4*(x^2+x*y+y^2+2*(x+y)+1) * ((q+r)*x*y) := by
    linarith only [mul_le_mul hw hs (by norm_num) (by linarith)]
  have hd : x-y = (r-q)*((q+r)*x*y) := by
    have := sub_pos.mpr hu.1
    have := sub_pos.mpr hv.1
    unfold x y
    field_simp
    ring
  have ht : hit (q^2)-hit (r^2) =
      27/4*(x^2+x*y+y^2+2*(x+y)+1) * ((q+r)*x*y) * (q-r) := by
    rw [neg_eq_iff_eq_neg.mp h₁,neg_eq_iff_eq_neg.mp h₂]
    change -early x - -early y = _
    rw [show -early x - -early y = -27/4*(x^2+x*y+y^2+2*(x+y)+1)*(x-y) by
      unfold early; ring,hd]
    ring
  rw [ht,abs_mul,abs_of_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 8) he)]
  exact mul_le_mul_of_nonneg_right he (abs_nonneg _)

theorem log_slope (hq : 1 < q) (hr : 1 < r) : |log q - log r| ≤ |q-r| := by
  have step {x y : ℝ} (hx : 1 < x) (hy : 1 < y) : log x-log y ≤ |x-y| := by
    have hp := one_pos.trans hx
    have hh := one_pos.trans hy
    rw [← log_div hp.ne' hh.ne']
    refine (log_le_sub_one_of_pos (div_pos hp hh)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hh]
    nlinarith only [le_abs_self (x-y),mul_le_mul_of_nonneg_left hy.le (abs_nonneg (x-y))]
  exact abs_sub_le_iff.mpr ⟨step hq hr,by rw [abs_sub_comm q]; exact step hr hq⟩

theorem rank_bound (he : 1 < E) (hf : 1 < F) :
    8*log 2 * |Ranks.rank (Ranks.decode E)-Ranks.rank (Ranks.decode F)| ≤
      |inferred E*E-inferred F*F| := by
  obtain ⟨⟨he₁,he₂⟩,_⟩ := Ranks.decoded he
  obtain ⟨⟨hf₁,hf₂⟩,_⟩ := Ranks.decoded hf
  have hp : 1+Ranks.decode E ∈ Ioc (1:ℝ) 2 := ⟨by linarith,by linarith⟩
  have hh : 1+Ranks.decode F ∈ Ioc (1:ℝ) 2 := ⟨by linarith,by linarith⟩
  have hc := slope hp hh
  change _ ≤ |hit (inferred E)-hit (inferred F)| at hc
  rw [← neg_sub_neg (hit (inferred F)),graph,graph,(recover hf).2,(recover he).2,
    abs_sub_comm (inferred F*F)] at hc
  have hl := log_pos one_lt_two
  rw [Ranks.rank,Ranks.rank,← sub_div,abs_div,abs_of_pos hl,mul_assoc,mul_div_cancel₀ _ hl.ne']
  exact (mul_le_mul_of_nonneg_left (log_slope hp.1 hh.1) (by norm_num : (0:ℝ) ≤ 8)).trans hc

theorem accuracy (he : 1 < E) (hu : u ∈ Ioc (1:ℝ) 4)
    (hp : |P+hit u| ≤ η) (hf : |E-era u| ≤ η) :
    |P-inferred E*E| ≤ 11/3*η := by
  have h := agreement (P := P) he hu
  rw [sub_neg_eq_add] at h
  linarith only [hp,hf,h]

end
end Tidal.Calibration
