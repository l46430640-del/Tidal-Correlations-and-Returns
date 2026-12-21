import Tidal.Collar.Window

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Collar
noncomputable section
open scoped NNReal

open Bounds Weighted
open scoped ContDiff ENat
variable {α : Type*} {b : Window α} {f g u v : Family α} {d e k l : ℕ}

theorem Ordinary.lower (h : Ordinary b k f) (hl : l ≤ k) : Ordinary b l f := by
  obtain ⟨C,hC,hf⟩ := h
  exact ⟨C,hC,hf.mono fun _ hi x hx => (hi x hx).lower hl⟩

theorem power_bound (s : Bounds.Scale α) (p : ℝ) : Bounds.Bounded s (s.size p) := by
  exact ⟨p,.of_forall fun i => by rw [Real.norm_eq_abs,abs_of_pos (s.pos _ _)]⟩

namespace Sized
variable (h : Sized b d k f)
include h

theorem bound : ∃ p, On b (fun i x =>
    Control (b.w i) k x (f i) (b.s.size p i * b.w i ^ d)) := by
  obtain ⟨_,hC,hf⟩ := h
  exact uniform hC hf

theorem smooth : On b (fun i x => ContDiffAt ℝ ∞ (f i) x) := by
  obtain ⟨_,_,hf⟩ := h
  exact hf.mono fun _ hi x hx => (hi x hx).smooth

theorem small (hd : 0 < d) (p : ℝ) : On b (fun i x => |f i x| ≤ b.s.size p i) := by
  obtain ⟨_,hC,hf⟩ := h
  exact (hf.and (b.small hC hd p)).mono fun _ hi x hx => (hi.1 x hx).value.trans hi.2

theorem lower (hl : l ≤ k) : Sized b d l f := by
  obtain ⟨C,hC,hf⟩ := h
  exact ⟨C,hC,hf.mono fun _ hi x hx => (hi x hx).lower hl⟩

theorem relax (he : e ≤ d) : Sized b e k f := by
  obtain ⟨p,hp⟩ := h.bound
  refine ⟨_,power_bound b.s p,(hp.and b.unit).mono fun i hi x hx => (hi.1 x hx).mono ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (b.pos i).le hi.2 he) (b.s.pos _ _).le

theorem congr (hg : On b (fun i x => g i =ᶠ[𝓝 x] f i)) : Sized b d k g := by
  obtain ⟨_,hc,hf⟩ := h
  exact ⟨_,hc,(hf.and hg).mono fun _ hi x hx => (hi.1 x hx).cong (hi.2 x hx)⟩

theorem add (hg : Sized b d k g) : Sized b d k (f+g) := by
  obtain ⟨_,hc,hf⟩ := h
  obtain ⟨_,hu,hg⟩ := hg
  refine ⟨_,hc.add hu,(hf.and hg).mono fun _ hi x hx => ?_⟩
  dsimp only
  rw [add_mul]; exact (hi.1 x hx).add (hi.2 x hx)

theorem sub (hg : Sized b d k g) : Sized b d k (f-g) := by
  obtain ⟨_,hc,hf⟩ := h
  obtain ⟨_,hu,hg⟩ := hg
  refine ⟨_,hc.add hu,(hf.and hg).mono fun _ hi x hx => ?_⟩
  dsimp only
  rw [add_mul]; exact (hi.1 x hx).sub (hi.2 x hx)

theorem mul (hg : Sized b e k g) : Sized b (d+e) k (f*g) := by
  obtain ⟨_,hc,hf⟩ := h
  obtain ⟨_,hu,hg⟩ := hg
  refine ⟨_,(Bounds.Bounded.const b.s ((2:ℝ)^k)).mul (hc.mul hu),
    (hf.and hg).mono fun _ hi x hx => ?_⟩
  exact ((hi.1 x hx).mul (hi.2 x hx)).mono (by rw [pow_add]; exact le_of_eq (by ring))

theorem mul_zero (hg : Sized b 0 k g) : Sized b d k (f*g) := h.mul hg

theorem scale (c : ℝ) : Sized b d k (fun i x => c*f i x) := by
  obtain ⟨_,hc,hf⟩ := h
  refine ⟨_,(Bounds.Bounded.const b.s |c|).mul hc,hf.mono fun _ hi x hx => ?_⟩
  dsimp only
  rw [mul_assoc]; exact (hi x hx).scale c

omit h in
theorem const {a : α → ℝ} (ha : Bounds.Bounded b.s a) :
    Sized b 0 k (fun i _ => a i) := by
  obtain ⟨p,hp⟩ := ha
  refine ⟨_,power_bound _ p,hp.mono fun i hi x _ => ?_⟩
  rw [Real.norm_eq_abs] at hi
  rw [pow_zero,mul_one]; exact (Control.const _).mono hi

omit h in
theorem down (hf : Sized b d (k+1) f) :
    Sized b d k (fun i => D (b.w i) (f i)) := by
  obtain ⟨_,hc,hs⟩ := hf
  exact ⟨_,hc,hs.mono fun _ hi x hx => (hi x hx).down⟩

omit h in
theorem deriv (hf : Sized b (d+1) (k+1) f) :
    Sized b d k (fun i => _root_.deriv (f i)) := by
  obtain ⟨_,hc,hs⟩ := hf
  refine ⟨_,hc,hs.mono fun i hi x hx => ?_⟩
  have he := (hi x hx).derivative (b.pos i)
  rwa [pow_succ,← mul_assoc,mul_div_cancel_right₀ _ (b.pos i).ne'] at he

end Sized

theorem Sized.of_value (hf : On b (fun i x => ContDiffAt ℝ ∞ (f i) x))
    {C : α → ℝ} (hc : Bounds.Bounded b.s C)
    (hv : On b (fun i x => |f i x| ≤ C i * b.w i ^ d)) : Sized b d 0 f := by
  refine ⟨_,hc,(hf.and hv).mono fun i hi x hx => ⟨hi.1 x hx,fun j hj => ?_⟩⟩
  rw [Nat.eq_zero_of_le_zero hj,Weighted.zero]; exact hi.2 x hx

theorem Sized.up (hv : Sized b d 0 f) (hd : Sized b d k (fun i => D (b.w i) (f i))) :
    Sized b d (k+1) f := by
  obtain ⟨p,hp⟩ := hv.bound
  obtain ⟨q,hq⟩ := hd.bound
  refine ⟨_,(power_bound b.s p).add (power_bound b.s q),
    (hp.and hq).mono fun i hi x hx => ?_⟩
  dsimp only
  rw [add_mul]
  have hu := hi.1 x hx
  have ht := hi.2 x hx
  exact Control.up hu.smooth (hu.value.trans (le_add_of_nonneg_right ht.nonneg))
    (ht.mono (le_add_of_nonneg_left hu.nonneg))

theorem Sized.mul_left (hf : Sized b 0 k f) (hg : Sized b d k g) : Sized b d k (f*g) := by
  rw [mul_comm]; exact hg.mul_zero hf

end
end Tidal.Collar
