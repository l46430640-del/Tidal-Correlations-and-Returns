import Tidal.Amplify.Units

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Amplify
noncomputable section
open scoped NNReal

open Weighted Real
open scoped ContDiff ENat
variable {U Z J C E w x : ℝ} {k : ℕ} {f g p q : ℝ → ℝ}

structure Pair (w : ℝ) (k : ℕ) (x C U E : ℝ) (f g : ℝ → ℝ) : Prop where
  base : Control w k x g (C*U)
  diff : Control w k x (f-g) E

theorem half {A : ℝ} (hf : Control w k x f A) (hg : Control w k x g A) :
    Control w k x (fun t => (f t+g t)/2) A ∧
    Control w k x (fun t => (f t-g t)/2) A := by
  have he : |(1:ℝ)/2| * (A+A) = A := by rw [abs_of_pos (by norm_num)]; ring
  constructor
  · apply (((hf.add hg).scale (1/2)).mono he.le).cong
    filter_upwards with t; simp only [Pi.add_apply]; ring
  · apply (((hf.sub hg).scale (1/2)).mono he.le).cong
    filter_upwards with t; simp only [Pi.sub_apply]; ring

namespace Pair

theorem split (hf : Pair w k x C U E f g) (hp : Pair w k x C U E p q) :
    Pair w k x C U E (fun t => (f t+p t)/2) (fun t => (g t+q t)/2) ∧
    Pair w k x C U E (fun t => (f t-p t)/2) (fun t => (g t-q t)/2) := by
  refine ⟨⟨(half hf.base hp.base).1,?_⟩,⟨(half hf.base hp.base).2,?_⟩⟩
  · apply (half hf.diff hp.diff).1.cong
    filter_upwards with t; simp only [Pi.sub_apply]; ring
  · apply (half hf.diff hp.diff).2.cong
    filter_upwards with t; simp only [Pi.sub_apply]; ring

variable (h : Input C U Z J E) (hf : Pair w k x C U E f g)
include h hf

theorem top : Control w k x f ((C+1)*(1+U)) := by
  have he := hf.diff.add hf.base
  rw [sub_add_cancel] at he
  exact he.mono (by linarith only [h.large,h.waves,h.small])

theorem prod (hp : Pair w k x C U E p q) :
    Control w k x (f*p-g*q) (2*unitCost k C U Z J E) := by
  have hq := h.quadratic k
  have ht := (hf.diff.mul (hp.top h)).mono hq
  have hg := hf.base.mono (show C*U ≤ (C+1)*(1+U) by linarith only [h.large,h.waves])
  have hu := (hp.diff.mul hg).mono hq
  rw [two_mul]
  apply (ht.add hu).cong
  filter_upwards with t; simp only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply]; ring

theorem twist {b : ℝ} (hz : exp b ≤ Z) (hp : Control w k x (fun t => p t-b) E) :
    Control w k x (fun t => exp (p t)*f t-exp b*g t) (2*unitCost k C U Z J E) := by
  obtain ⟨hx,hd⟩ := h.mixed (exp_pos b).le hz k
  have ht := ((hp.exponential h.small).mul (hf.top h)).mono hx
  have hb := (Control.const b.exp).mul hf.diff
  rw [abs_of_pos (exp_pos b)] at hb
  rw [two_mul]
  apply (ht.add (hb.mono hd)).cong
  filter_upwards with t; simp only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply]; ring

end Pair

theorem Input.drift {b : ℝ} (h : Input C U Z J E) (hz : exp b ≤ Z)
    (hp : Control w k x (fun t => p t-b) E) :
    Control w k x (fun t => exp (p t)-exp b) (unitCost k C U Z J E) := by
  have hm := (h.mixed (exp_pos b).le hz k).1
  have := h.large
  have := h.waves
  have ha := hp.exponential h.small
  apply ha.mono
  exact (le_mul_of_one_le_right ha.nonneg (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (zero_le_one.trans h.large)) (le_add_of_nonneg_right h.waves))).trans
    ((le_mul_of_one_le_left (mul_nonneg ha.nonneg (by positivity)) (one_le_pow₀ (by norm_num))).trans hm)

end
end Tidal.Amplify
