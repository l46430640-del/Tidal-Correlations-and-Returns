import Tidal.Panorama.Windows
import Tidal.Passage.Moving
import Tidal.Section.Transfer

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Panorama
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}

theorem range (hx : 1 < x) : 0 < 1/x ∧ 1/x < 1 := by
  have hp := zero_lt_one.trans hx
  exact ⟨by positivity,(div_lt_one hp).mpr hx⟩

theorem normalized (hx : 1 < x) : parameter x+1/parameter x = 2*x := by
  have hp := zero_lt_one.trans (shape hx).ordered
  rw [← eq_sub_iff_add_eq',div_eq_iff hp.ne']
  unfold parameter
  linear_combination sq_sqrt (by nlinarith only [hx] : 0 ≤ x^2-1)

theorem log_form (hx : 1 < x) :
    integral (parameter x) = log (2+1/x)-log (2-1/x) := by
  have hp := zero_lt_one.trans (shape hx).ordered
  have hh := zero_lt_one.trans hx
  obtain ⟨hl,hr⟩ := range hx
  rw [Passage.integral,← log_div (by linarith : 2+1/x ≠ 0) (by linarith : 2-1/x ≠ 0)]
  congr 1
  have he := normalized hx
  field_simp at he
  have hn : parameter x^2-parameter x+1 ≠ 0 := by nlinarith only [sq_nonneg (parameter x-1/2)]
  have hn' : 2-1/x ≠ 0 := by linarith
  rw [div_eq_div_iff hn hn']
  field_simp
  linarith only [he]

theorem log_lip (hx : 1 < x) (hy : 1 < y) :
    |integral (parameter x)-integral (parameter y)| ≤ 2*|1/x-1/y| := by
  obtain ⟨hl,hr⟩ := range hx
  obtain ⟨hl',hr'⟩ := range hy
  rw [log_form hx,log_form hy,sub_sub_sub_comm]
  refine (abs_sub ..).trans ((add_le_add
    (Section.log_diff one_pos (by linarith) (by linarith))
    (Section.log_diff one_pos (by linarith) (by linarith))).trans ?_)
  rw [one_mul,one_mul,add_sub_add_left_eq_sub,sub_sub_sub_cancel_left,abs_sub_comm (1/y),two_mul]

namespace Estimate
variable (e : Estimate a i x)
include e

theorem reciprocal :
    |1/x-1/ratio a i| ≤ 30*err a i := by
  have hp := zero_lt_one.trans e.large
  have hh := zero_lt_one.trans (one a i)
  rw [one_div,one_div,inv_sub_inv hp.ne' hh.ne',abs_div,abs_mul,abs_of_pos hp,
    abs_of_pos hh,abs_sub_comm,div_le_iff₀ (by positivity)]
  linarith only [e.close,mul_le_mul_of_nonneg_right e.large.le (mul_pos (err_pos a i) hh).le]

theorem relative (f : Band a i) : |parameter x/Q a i-1| ≤ 68*small a i := by
  have hq := zero_lt_one.trans (high a i)
  have hr := zero_lt_one.trans (one a i)
  have hs : 0 < small a i := exp_pos _
  have h₁ : |major x-major (ratio a i)| ≤ 4*small a i := by
    apply le_of_sq_le_sq _ (by positivity)
    have ht := e.reciprocal
    unfold err at ht
    linarith only [root_change e.large (one a i),ht,sq_nonneg (small a i)]
  have h₂ : |major x| ≤ 1 := by
    rw [abs_of_pos (by linarith only [below e.large] : 0 < major x)]
    linarith only [(shape e.large).positive]
  have h₃ : err a i ≤ small a i := by
    have hl := f.late
    unfold err at *
    nlinarith only [hs,hl]
  have h₄ : ratio a i ≤ Q a i := by rw [← parameter_eq]; exact le_add_of_nonneg_right (sqrt_nonneg _)
  have he (y : ℝ) (hy : 0 < y) : parameter y = 2*y*major y := by rw [major]; field_simp
  rw [div_sub_one hq.ne',abs_div,abs_of_pos hq,div_le_iff₀ hq]
  rw [show parameter x-Q a i =
      2*(x-ratio a i)*major x+2*ratio a i*(major x-major (ratio a i)) by
      rw [← parameter_eq]; linear_combination he x (zero_lt_one.trans e.large)-he _ hr]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos hr,abs_of_pos (two_pos : (0:ℝ)<2)]
  linarith only [mul_le_mul e.close h₂ (abs_nonneg _) (by have := err_pos a i; positivity),
    mul_le_mul_of_nonneg_left h₁ hr.le,mul_le_mul_of_nonneg_right h₃ hr.le,
    mul_le_mul_of_nonneg_left h₄ hs.le]

theorem integrated (f : Band a i) {γ : ℝ → ℝ} (hd : 0 < δ) (hb : 2*small a i/δ ≤ 1/2)
    (hs : ∀ t ∈ Icc (incoming a i) (outgoing a i), δ ≤ |sin (γ t)|)
    (hv : Tidal.Data.CausalOn a.o γ (incoming a i) (outgoing a i)) :
    |Passage.measured a i γ - integral (parameter x)| ≤ error a i δ + 60*err a i := by
  refine (abs_sub_le _ (integral (Q a i)) _).trans (add_le_add (f.moving hd hb hs hv) ?_)
  rw [abs_sub_comm,← parameter_eq]
  linarith only [log_lip e.large (one a i),e.reciprocal]

end Estimate

theorem calibration (hx : 1 < x) :
    magnetic (parameter x) = mag x ∧ Passage.scalar (parameter x) = mix x := by
  have hh := zero_lt_one.trans hx
  have hp := zero_lt_one.trans (shape hx).ordered
  have ha := normalized hx
  rw [Passage.magnetic,mag,Passage.scalar,mix,ha]
  have he : (parameter x-1/parameter x)^2 = (2*x)^2-4 := by
    rw [← ha]
    field_simp
    ring
  rw [he]
  constructor
  · conv_rhs => rw [show x = (parameter x+1/parameter x)/2 by linarith only [ha]]
    field_simp
    ring
  field_simp
  ring

theorem uniqueness (hx : 1 < x) (hy : 1 < y)
    (hh : magnetic (parameter x) = magnetic (parameter y) ∨
      Passage.scalar (parameter x) = Passage.scalar (parameter y)) : x = y := by
  rw [(calibration hx).1,(calibration hy).1,(calibration hx).2,(calibration hy).2] at hh
  rcases hh with h|h
  · apply (sq_eq_sq₀ (zero_lt_one.trans hx).le (zero_lt_one.trans hy).le).mp
    unfold mag at h
    linarith only [h]
  have hu := lower_mix hx hy
  rw [h,sub_self,abs_zero] at hu
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [hu]))

end
end Tidal.Panorama
