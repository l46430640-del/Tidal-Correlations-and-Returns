import Tidal.Collar.Inverse
import Tidal.Collar.Blend

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Collar
noncomputable section
open scoped NNReal

open Bounds Weighted
open scoped ContDiff ENat
variable {α : Type*} {b : Window α} {f g u v : Family α} {d e k l : ℕ}

structure Close (b : Window α) (d k : ℕ) (f g : Family α) : Prop where
  ref : Sized b 0 k g
  diff : Sized b d k (f-g)

namespace Close
variable (h : Close b d k f g)
include h

theorem test : Sized b 0 k f := by
  have hu := (h.diff.relax (Nat.zero_le d)).add h.ref
  rwa [sub_add_cancel] at hu

theorem lower (hl : l ≤ k) : Close b d l f g :=
  ⟨h.ref.lower hl,h.diff.lower hl⟩

theorem relax (he : e ≤ d) : Close b e k f g :=
  ⟨h.ref,h.diff.relax he⟩

theorem add (h' : Close b d k u v) : Close b d k (f+u) (g+v) := by
  refine ⟨h.ref.add h'.ref,?_⟩
  rw [add_sub_add_comm]; exact h.diff.add h'.diff

theorem sub (h' : Close b d k u v) : Close b d k (f-u) (g-v) := by
  refine ⟨h.ref.sub h'.ref,?_⟩
  rw [sub_sub_sub_comm]; exact h.diff.sub h'.diff

theorem scale (c : ℝ) :
    Close b d k (fun i x => c*f i x) (fun i x => c*g i x) := by
  refine ⟨h.ref.scale c,?_⟩
  have he := h.diff.scale c
  simp only [Pi.sub_apply,mul_sub] at he
  exact he

theorem mul (h' : Close b d k u v) : Close b d k (f*u) (g*v) := by
  refine ⟨h.ref.mul_zero h'.ref,?_⟩
  rw [show f*u-g*v = (f-g)*u + g*(u-v) by ring]
  exact (h.diff.mul_zero h'.test).add (h.ref.mul_left h'.diff)

theorem inv (hd : 0 < d) (ha : Apart b g) : Close b d k f⁻¹ g⁻¹ := by
  have hb := ha.keep hd h.diff
  have hg := h.ref.inv ha
  have hf := h.test.inv hb
  refine ⟨hg,?_⟩
  apply ((((h.diff.mul_zero hf).mul_zero hg).scale (-1))).congr
  refine ((h.ref.smooth.and h.test.smooth).and (ha.ne.and hb.ne)).mono fun i hi x hx => ?_
  filter_upwards [(hi.1.1 x hx).continuousAt.eventually_ne (hi.2.1 x hx),
    (hi.1.2 x hx).continuousAt.eventually_ne (hi.2.2 x hx)] with y hy hz
  simp only [Pi.inv_apply,Pi.sub_apply,Pi.mul_apply]
  field_simp
  ring

theorem div (h' : Close b d k u v) (hd : 0 < d) (ha : Apart b v) :
    Close b d k (f/u) (g/v) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]; exact h.mul (h'.inv hd ha)

omit h in
theorem deriv (hf : Close b (d+1) (k+1) f g) (hg : Sized b 0 k (fun i => _root_.deriv (g i))) :
    Close b d k (fun i => _root_.deriv (f i)) (fun i => _root_.deriv (g i)) := by
  refine ⟨hg,hf.diff.deriv.congr ?_⟩
  refine (hf.test.smooth.and hf.ref.smooth).mono fun i hi x hx => ?_
  filter_upwards [near_diff (hi.1 x hx),near_diff (hi.2 x hx)] with y hy hz
  simp only [Pi.sub_apply,deriv_sub hy hz]

end Close

theorem Ordinary.deriv (hf : Ordinary b (k+1) f) :
    Ordinary b k (fun i => _root_.deriv (f i)) := by
  obtain ⟨C,hc,hs⟩ := hf
  exact ⟨C,hc,hs.mono fun _ hi x hx => (hi x hx).ordinary⟩

theorem Ordinary.const {a : α → ℝ} (ha : Bounds.Bounded b.s a) :
    Ordinary b k (fun i _ => a i) := by
  obtain ⟨p,hp⟩ := ha
  refine ⟨_,power_bound _ p,hp.mono fun i hi x _ => ?_⟩
  rw [Real.norm_eq_abs] at hi
  exact (Control.const _).mono hi

theorem blend_close (hu : Sized b 0 k u) (hf : Ordinary b k f) (hg : Ordinary b k g)
    (he : ∀ᶠ i in b.s.l, Takeoff.Agree 0 k (f i) (g i)) :
    Close b k k (fun i => blend (u i) (f i) (g i)) g := by
  have hh := hu.mul_left (hf.contact hg he)
  have ht : (fun i => blend (u i) (f i) (g i)) - g = u*(f-g) := add_sub_cancel_left g _
  exact ⟨hg.basic,by rw [ht]; exact hh⟩

end
end Tidal.Collar
