import Tidal.Weighted.Taylor
import Tidal.Collar.Piece

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Collar
noncomputable section
open scoped NNReal

open Bounds Weighted
open scoped ContDiff ENat
abbrev Family (α : Type*) := α → ℝ → ℝ

structure Window (α : Type*) where
  s : Bounds.Scale α
  w : α → ℝ
  pos : ∀ i, 0 < w i
  tiny : ∀ p, ∀ᶠ i in s.l, w i ≤ s.size p i

variable {α : Type*} {b : Window α} {f g u v : Family α} {d e k l : ℕ}

def On (b : Window α) (P : α → ℝ → Prop) :=
  ∀ᶠ i in b.s.l, ∀ x, |x| ≤ b.w i → P i x

theorem Window.nhds (b : Window α) (i : α) : ∀ᶠ x in 𝓝 (0:ℝ), |x| ≤ b.w i :=
  by
    filter_upwards [ball_mem_nhds (0:ℝ) (b.pos i)] with x hx
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs] at hx
    exact hx.le

theorem Window.unit (b : Window α) : ∀ᶠ i in b.s.l, b.w i ≤ 1 := by
  simpa using b.tiny 0

theorem Window.small (b : Window α) {C : α → ℝ} (hc : Bounds.Bounded b.s C)
    (hd : 0 < d) (p : ℝ) : ∀ᶠ i in b.s.l, C i * b.w i ^ d ≤ b.s.size p i := by
  obtain ⟨k,hk⟩ := hc
  filter_upwards [hk,b.unit,b.tiny (p-k)] with i hi hw ht
  rw [Real.norm_eq_abs] at hi
  have hm : b.w i^d ≤ b.w i := pow_le_of_le_one (b.pos i).le hw hd.ne'
  exact (mul_le_mul ((le_abs_self _).trans hi) (hm.trans ht) (pow_nonneg (b.pos i).le _)
    (b.s.pos _ _).le).trans (by rw [← Bounds.Scale.plus,add_sub_cancel])

/-- Bounds for ordinary spatial derivatives. -/
def Ordinary (b : Window α) (k : ℕ) (f : Family α) :=
  ∃ C : α → ℝ, Bounds.Bounded b.s C ∧ On b (fun i x => Control 1 k x (f i) (C i))

/-- Bounds of order w^d with spatial derivatives scaled by the width w. -/
def Sized (b : Window α) (d k : ℕ) (f : Family α) :=
  ∃ C : α → ℝ, Bounds.Bounded b.s C ∧
    On b (fun i x => Control (b.w i) k x (f i) (C i * b.w i ^ d))

def Apart (b : Window α) (f : Family α) :=
  ∃ p : ℝ, On b (fun i x => b.s.size p i ≤ |f i x|)

def Positive (b : Window α) (f : Family α) :=
  ∃ p : ℝ, On b (fun i x => b.s.size p i ≤ f i x)

theorem Positive.apart (h : Positive b f) : Apart b f := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,hp.mono fun i hi x hx => (hi x hx).trans (le_abs_self _)⟩

theorem Positive.pos (h : Positive b f) : On b (fun i x => 0 < f i x) := by
  obtain ⟨p,hp⟩ := h
  exact hp.mono fun i hi x hx => (b.s.pos _ _).trans_le (hi x hx)

theorem Apart.ne (h : Apart b f) : On b (fun i x => f i x ≠ 0) := by
  obtain ⟨p,hp⟩ := h
  exact hp.mono fun i hi x hx => abs_pos.mp ((b.s.pos _ _).trans_le (hi x hx))

theorem Ordinary.basic (h : Ordinary b k f) : Sized b 0 k f := by
  obtain ⟨C,hC,hf⟩ := h
  refine ⟨C,hC,?_⟩
  unfold On at *
  filter_upwards [hf,b.unit] with i hi hm x hx
  rw [pow_zero,mul_one]
  exact (hi x hx).shrink (by rwa [abs_of_pos (b.pos i)])

theorem Ordinary.contact (h : Ordinary b k f) (hg : Ordinary b k g)
    (he : ∀ᶠ i in b.s.l, Takeoff.Agree 0 k (f i) (g i)) : Sized b k k (f-g) := by
  obtain ⟨C,hC,hf⟩ := h
  obtain ⟨D,hD,hd⟩ := hg
  exact ⟨_,hC.add hD,(hf.and (hd.and he)).mono fun _ hi => Weighted.contact hi.1 hi.2.1 hi.2.2⟩

theorem uniform {C : α → ℝ} (hc : Bounds.Bounded b.s C)
    (hh : On b (fun i x => Control (b.w i) k x (f i) (C i * b.w i ^ d))) :
    ∃ p, On b (fun i x => Control (b.w i) k x (f i) (b.s.size p i * b.w i ^ d)) := by
  obtain ⟨p,hp⟩ := hc
  refine ⟨p,(hh.and hp).mono fun i hi x hx => (hi.1 x hx).mono ?_⟩
  rw [Real.norm_eq_abs] at hi
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hi.2) (pow_nonneg (b.pos i).le _)

end
end Tidal.Collar
