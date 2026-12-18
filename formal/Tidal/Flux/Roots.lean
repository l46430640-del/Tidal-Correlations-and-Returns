import Tidal.Flux.Strip
import Tidal.Transverse.Sheet

open Set Filter Topology Real
namespace Tidal.Flux
noncomputable section
open Turn State MeasureTheory

/-! At a zero with small twist, 2n/v must lie near one of r and 1/r.
A fixed excluded level therefore costs just two strips in log n. -/

open Transverse

def speed (x : State) := |x 2|
def reading (x : State) := phaseR (State.h x) (speed x)
def gap (x : State) := √(State.h x^2-speed x^2)

variable {x : State} {c ε v r m : ℝ}

theorem zero_eq (hx : x 1 = 0) :
    4*n x*(State.h x-n x) = speed x^2 + φ x := by
  simpa [speed,State.j,hx] using constraint x

theorem gap_sq (hx : x 1 = 0) :
    gap x^2 = State.h x^2-speed x^2 ∧
    gap x^2 = (State.h x-2*n x)^2+φ x ∧ speed x < State.h x := by
  have he : State.h x^2-speed x^2 = (State.h x-2*n x)^2+φ x := by linarith only [zero_eq hx]
  have hp : 0 < φ x := exp_pos _
  have hv : 0 < State.h x^2-speed x^2 := by rw [he]; positivity
  exact ⟨sq_sqrt hv.le,(sq_sqrt hv.le).trans he,
    lt_of_pow_lt_pow_left₀ 2 (hpos x).le (sub_pos.mp hv)⟩

theorem reading_eq (hx : x 1 = 0) (hv : 0 < speed x) :
    reading x ∈ Ioo (0:ℝ) 1 ∧
    (2*n x-speed x*reading x)*(speed x-2*n x*reading x) = φ x*reading x ∧
    State.h x*(1-reading x) ≤ gap x := by
  obtain ⟨h1,h2,he⟩ := phase_eq hv (gap_sq hx).2.2
  change 0 < reading x at h1
  change reading x < 1 at h2
  change 2*State.h x*reading x = speed x*(1+reading x^2) at he
  refine ⟨⟨h1,h2⟩,?_,?_⟩
  · linarith only [congrArg (fun z => 2*n x*z) he,congrArg (fun z => z*reading x) (zero_eq hx)]
  have hh : reading x * (State.h x+gap x) = speed x :=
    div_mul_cancel₀ _ (by have := hpos x; positivity)
  have hg : 0 ≤ gap x := sqrt_nonneg _
  apply le_of_mul_le_mul_right _ (add_pos_of_pos_of_nonneg (hpos x) hg)
  linarith only [(gap_sq hx).1,congrArg (fun z => z*State.h x) hh,
    mul_le_mul_of_nonneg_left (gap_sq hx).2.2.le hv.le]
theorem fold (hc : Level c) (he : 0 < ε) (he' : ε ≤ 1/48)
    (hr : |r-c| ≤ ε) (hm : |m-r| * |1-m*r| ≤ ε^2) :
    |m-c| ≤ 12*ε ∨ |m-1/c| ≤ 12*ε := by
  have hp : 0 < c := by linarith [hc.1]
  by_cases h : |m-r| ≤ ε
  · exact Or.inl ((abs_sub_le m r c).trans (by linarith))
  right
  have hl : |1-m*r| ≤ ε := by
    by_contra! hh
    exact (show ε^2 < |m-r| * |1-m*r| from by
      rw [sq]; exact mul_lt_mul_of_pos_of_nonneg (lt_of_not_ge h).le hh he (abs_nonneg _)).not_ge hm
  have hi : 1/c ≤ 2 := (div_le_iff₀ hp).mpr (by linarith [hc.1])
  have hq : 0 < 1/c := by positivity
  have h1 : |r*(m-1/c)| ≤ 3*ε := by
    rw [show r*(m-1/c) = -(1-m*r) - (1/c)*(r-c) by field_simp; ring]
    refine (abs_sub ..).trans ?_
    rw [abs_neg,abs_mul,abs_of_pos hq]
    linarith only [hl,mul_le_mul hi hr (abs_nonneg _) (by norm_num)]
  have h2 : 1/4 ≤ r := by linarith [(abs_le.mp hr).1,hc.1]
  rw [abs_mul, abs_of_pos (by linarith : 0 < r)] at h1
  linarith only [h1,mul_le_mul_of_nonneg_right h2 (abs_nonneg (m-1/c))]

theorem log_close {p l : ℝ} (hp : 0 < |p|) (hc : 1/2 ≤ c) (he : ε ≤ 1/48)
    (hh : |2*exp l/|p|-c| ≤ 12*ε) : |l-center c p| ≤ 48*ε := by
  have h1 : 1 ≤ (2*exp l/|p|)*2^2 := by linarith [(abs_le.mp hh).1]
  have h2 : 0 < c := by linarith
  have hu := log_secant (by positivity) h2 h1 (by linarith)
  rw [log_div (by positivity) hp.ne',log_mul (by norm_num) (exp_pos _).ne',log_exp] at hu
  rw [center,log_div (by positivity) (by norm_num),log_mul hp.ne' h2.ne']
  rw [abs_le] at hu ⊢
  constructor <;> linarith only [hh,hu]

theorem near_level (hx : x 1 = 0) (hv : 0 < speed x) (hc : Level c)
    (he : 0 < ε) (he' : ε ≤ 1/48) (hφ : φ x ≤ speed x^2*ε^2)
    (hr : |reading x-c| ≤ ε) :
    |x 3-center c (x 2)| ≤ 48*ε ∨ |x 3-center (1/c) (x 2)| ≤ 48*ε := by
  obtain ⟨hh,hu,_⟩ := reading_eq hx hv
  let m := 2*n x/speed x
  have hm : (m-reading x)*(1-m*reading x) = φ x*reading x/speed x^2 := by
    unfold m
    field_simp
    linarith only [hu]
  have hd : |m-reading x| * |1-m*reading x| ≤ ε^2 := by
    rw [← abs_mul,hm,abs_of_pos (div_pos (mul_pos (show 0 < φ x from exp_pos _) hh.1) (sq_pos_of_pos hv)),
      div_le_iff₀ (sq_pos_of_pos hv),mul_comm (ε^2)]
    exact (mul_le_of_le_one_right (show 0 ≤ φ x from (exp_pos _).le) hh.2.le).trans hφ
  rcases fold hc he he' hr hd with h|h
  · exact Or.inl (log_close hv hc.1 he' h)
  exact Or.inr (log_close hv ((one_div_le_one_div_of_le
    (by linarith [hc.1] : 0 < c) (show c ≤ 2 by linarith [hc.2]))) he' h)

theorem root_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b^2 = a^2 + v)
    (hv : 0 ≤ v) (he : v ≤ exp (-m)*b^2) (hm : 1 ≤ m) {t : ℝ} (ht : 2*t ≤ m) :
    b/2 ≤ a ∧ tanh t * b ≤ a := by
  have hu : a ≤ b := le_of_sq_le_sq (by linarith) hb
  have hl : (1-exp (-m))*b ≤ a := by
    rcases hb.eq_or_lt with h0|hp
    · simpa only [← h0,mul_zero] using ha
    apply le_of_mul_le_mul_right _ hp
    linarith only [h,he,mul_le_mul_of_nonneg_left hu ha]
  have hf : exp (-m) ≤ 1/2 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp m])
  have hg : tanh t ≤ 1-exp (-m) := by
    have hx := exp_le_exp.mpr (show -m+t ≤ -t by linarith)
    have hy := exp_le_exp.mpr (show -m+ -t ≤ -t by linarith)
    rw [exp_add] at hx hy
    rw [tanh_eq,div_le_iff₀ (by positivity)]
    linarith
  exact ⟨by linarith [mul_le_mul_of_nonneg_right hf hb],
    (mul_le_mul_of_nonneg_right hg hb).trans hl⟩

end
end Tidal.Flux
