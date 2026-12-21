import Tidal.Collar.Algebra

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Collar
noncomputable section
open scoped NNReal

open Bounds Weighted
open scoped ContDiff ENat
variable {α : Type*} {b : Window α} {f g u v : Family α} {d e k l : ℕ}

theorem near_diff {x : ℝ} {v : ℝ → ℝ} (h : ContDiffAt ℝ ∞ v x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v y :=
  ((Takeoff.grade h 1).eventually (by simp)).mono fun _ hy => hy.differentiableAt (by simp)

theorem Sized.inv (h : Sized b 0 k f) (ha : Apart b f) : Sized b 0 k f⁻¹ := by
  have ht : Sized b 0 0 f⁻¹ := by
    have hn := ha.ne
    obtain ⟨p,hp⟩ := ha
    refine of_value ((h.smooth.and hn).mono fun _ hi x hx =>
      (hi.1 x hx).inv (hi.2 x hx)) (power_bound b.s (-p)) ?_
    refine hp.mono fun i hi x hx => ?_
    simp only [Pi.inv_apply,pow_zero,mul_one,Bounds.Scale.neg,abs_inv]
    simpa only [one_div] using one_div_le_one_div_of_le (b.s.pos _ _) (hi x hx)
  induction k with
  | zero => exact ht
  | succ k ih =>
    have hi := ih (h.lower k.le_succ)
    apply ht.up
    apply (((h.down.mul_zero hi).mul_zero hi).scale (-1)).congr
    refine (h.smooth.and ha.ne).mono fun i hh x hx => ?_
    have ne := hh.2 x hx
    filter_upwards [near_diff (hh.1 x hx),(hh.1 x hx).continuousAt.eventually_ne ne]
      with y hd hy
    simp only [D,Pi.mul_apply,Pi.inv_apply,deriv_inv'' hd hy]
    ring

theorem protect {p : ℝ} (s : Bounds.Scale α) :
    ∀ᶠ i in s.l, 2 * s.size (p-1) i ≤ s.size p i := by
  simpa using s.absorb 2 (p-1)

theorem Apart.keep (h : Apart b g) (hd : 0 < d) (he : Sized b d k (f-g)) :
    Apart b f := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p-1,?_⟩
  unfold On at *
  filter_upwards [hp,he.small hd (p-1),protect (p := p) b.s] with i hi hf hm x hx
  have hu := hf x hx
  simp only [Pi.sub_apply] at hu
  linarith only [hi x hx,hu,hm,abs_sub_abs_le_abs_sub (g i x) (f i x),abs_sub_comm (g i x) (f i x)]

theorem Positive.keep (h : Positive b g) (hd : 0 < d) (he : Sized b d k (f-g)) :
    Positive b f := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p-1,?_⟩
  unfold On at *
  filter_upwards [hp,he.small hd (p-1),protect (p := p) b.s] with i hi hf hm x hx
  have hu := hf x hx
  simp only [Pi.sub_apply,abs_le] at hu
  linarith only [hi x hx,hu,hm]

end
end Tidal.Collar
