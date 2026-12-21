import Tidal.Replica.Detection

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}
open Passage Shadow
variable {z : Train} {i : ℕ}

def stop (s : Model) (x : ℝ) := limUnder atTop (elapsed s x)
def left (s : Model) (x T : ℝ) := stop s x-elapsed s x T

def pseudoscalar (s : Model) (p : Point) := |(s.scalar p).im|
def normalized (s : Model) (p : Point) := pseudoscalar s p / s.theta p^4

theorem Copy.pseudoscalar (h : Copy s r t x) :
    Replica.pseudoscalar s (r.site t x) = r.units s^4 * Passage.invariant r.o t (r.angle x) := by
  rw [Replica.pseudoscalar,h.scalar,← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,abs_mul,abs_of_pos (pow_pos (r.positive s) 4)]
  rfl

theorem Copy.normalized (h : Copy s r t x) (hh : tilt (r.o.s t) (r.angle x) = 0) :
    Replica.normalized s (r.site t x) = Passage.normalized r.o t (r.angle x) := by
  have hl := lapse_pos h.1 (r.angle x)
  have hp := r.o.hpos h.1
  have hu := r.positive s
  rw [Replica.normalized,h.pseudoscalar,h.expansion,Passage.normalized,Surge.reserve]
  simp only [Reference.polar,Reference.ell,tr,pose,Polar.rates,hh,mul_zero,zero_div,add_zero]
  field_simp

namespace Normal
variable (h : Normal s r x)
include h

theorem lifetime :
    Tendsto (elapsed s x) atTop (𝓝 (stop s x)) ∧
      ∀ᶠ t in atTop,
        r.units s*left s x (r.clock t) ∈
          Icc (2/3*Surge.reserve r.o (r.angle x) t) (8/3*Surge.reserve r.o (r.angle x) t) := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp h
  obtain ⟨L,hL,hf⟩ := Surge.lifetime (hb _ le_rfl).1 (fun u hu => (hb _ hu).elapsed)
  have he : Tendsto (elapsed s x) atTop (𝓝 (L/r.units s)) := by
    refine Reference.transfer (r := r) ((hL.div_const (r.units s)).congr ?_)
    intro t
    rw [elapsedAt,mul_div_cancel_left₀ _ (r.positive s).ne']
  rw [stop,he.limUnder_eq]
  refine ⟨he,?_⟩
  filter_upwards [eventually_ge_atTop b] with t ht
  rw [left,stop,he.limUnder_eq,mul_sub,mul_div_cancel₀ _ (r.positive s).ne']
  exact hf _ ht

theorem clock_end : Tendsto (left s x) atTop (𝓝 0) := by
  have he := h.lifetime.1.const_sub (stop s x)
  rw [sub_self] at he
  exact he

theorem positive : ∀ᶠ T in atTop, 0 < left s x T := by
  filter_upwards [eventually_ge_atTop (r.clock r.o.a),
    r.time_late.eventually h.lifetime.2] with T ht hh
  rw [Reference.right ht] at hh
  exact pos_of_mul_pos_right ((mul_pos (by norm_num : (0:ℝ) < 2/3)
    (Surge.reserve_pos (r.time_mem T) _)).trans_le hh.1) (r.positive s).le

theorem peak_time :
    ∀ᶠ t in atTop, tilt (r.o.s t) (r.angle x) = 0 →
      s.theta (r.site t x)*left s x (r.clock t) ∈ Icc (2/3:ℝ) (8/3) := by
  filter_upwards [h.lifetime.2,h] with t hb hc hh
  have hr := Surge.reserve_pos hc.1 (r.angle x)
  have he := hc.expansion
  simp only [Reference.polar,tr,pose,Polar.rates,hh,mul_zero,zero_div,add_zero] at he
  rw [he,show r.o.h t/r.ell t x = (Surge.reserve r.o (r.angle x) t)⁻¹ by
    rw [Surge.reserve,inv_div]; rfl,← div_eq_mul_inv,div_mul_eq_mul_div]
  exact ⟨(le_div_iff₀ hr).mpr hb.1,(div_le_iff₀ hr).mpr hb.2⟩

end Normal

end
end Tidal.Replica
