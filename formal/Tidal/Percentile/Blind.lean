import Tidal.Percentile.Mixed
import Tidal.Percentile.Signal

open Set Real
namespace Tidal.Percentile
noncomputable section
open Letter Letter.Scan
open scoped Classical

def common (I : Finset ℕ) (A B : ℕ → ℝ) (s : ℝ) :=
  joint I (position I A) (position I B) s s

/-- The diagonal part of the mixture, estimated from the proportion
in both upper tails. Neither list needs to retain the cut labels. -/
def shared (I : Finset ℕ) (A B : ℕ → ℝ) (s : ℝ) :=
  (common I A B s-s^2)/(s*(1-s))

structure Blind (w t : ℝ) (I : Finset ℕ) (σ τ : ℝ → ℂ) : Prop where
  both : ∀ c e, ∀ s ∈ Ioc (0:ℝ) (1/2),
    |common I (raw σ c) (raw τ e) s - ((1-w)*s+w*s^2)| ≤ 2*loss s+t
  one : ∀ c e, ∀ s ∈ Ioc (0:ℝ) (1/2),
    |common I (raw σ c) (height τ e) s - ((1-w)*s+w*s^2)| ≤ loss s+t
  attained : ∀ e, |common I (raw σ (switch σ)) (height τ e) (1/2) -
    ((1-w)*low (1/2)+w/4)| ≤ t

variable {w r t s : ℝ} {I : Finset ℕ} {σ τ : ℝ → ℂ}

theorem common_relabel (I : Finset ℕ) (A B : ℕ → ℝ) {f g : ℝ → ℝ}
    (hf : StrictMono f) (hg : StrictMono g) :
    common I (f ∘ A) (g ∘ B) = common I A B := by
  ext s
  rw [common,common,relabel I A hf,relabel I B hg]

private theorem transfer {A B : ℕ → ℝ} {X Y : ℕ → Prop} {d e u v : ℝ}
    (hx : Within I (top I A s) X d) (hy : Within I (top I B s) Y e)
    (hh : |rate I (fun i => X i ∧ Y i)-u| ≤ r) (hl : d+e+r ≤ v) :
    |common I A B s-u| ≤ v :=
  (abs_sub_le _ (rate I (fun i => X i ∧ Y i)) _).trans
    ((add_le_add (hx.inter hy) hh).trans hl)

private theorem square {X Y : ℕ → ℝ} (h : Fits w r I X Y) (hs : s ∈ Icc (0:ℝ) 1) :
    |joint I X Y s s-((1-w)*s+w*s^2)| ≤ r := by
  simpa only [law,cap_id hs,min_self,sq] using h s s

theorem Signal.nonempty (h : Signal w r I σ τ) (hr : r < 1) : I.Nonempty := by
  by_contra he
  have hx := h.calibrated (fun _ => .late) (fun _ => .late) 1 1
  rw [Finset.not_nonempty_iff_eq_empty.mp he] at hx
  norm_num [joint,rate,law,cap] at hx
  exact hr.not_ge hx

theorem Signal.blind {A C x y : ℝ} {b : Logbook A C x} {a : Logbook A C y}
    {g : Weaver.Metric} {f : Axes b} {j : Axes a} (h : Signal w r I (f.signal g) (j.signal g))
    (z : Readings g f) (z' : Readings g j) (hr : 0 ≤ r) (hi : I.Nonempty) (ht : 17*r ≤ t) :
    Blind w t I (f.signal g) (j.signal g) := by
  have flat := fun c e => (h.calibrated c e).flat
    (fun i => (score_unit z c i).2) (fun i => (score_unit z' e i).2)
  constructor
  · intro c e s hs
    obtain ⟨hx,hy⟩ := flat c e
    have hm : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,by linarith [hs.2]⟩
    exact transfer (raw_near hs.1 hs.2 z hx hi) (raw_near hs.1 hs.2 z' hy hi)
      (square (h.calibrated c e) hm) (by linarith)
  · intro c e s hs
    obtain ⟨hx,hy⟩ := flat c (fun _ => e)
    have hm : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,by linarith [hs.2]⟩
    exact transfer (raw_near hs.1 hs.2 z hx hi) (fixed_near hm z' e hy hi)
      (square (h.calibrated c (fun _ => e)) hm) (by linarith)
  intro e
  let c := switch (f.signal g)
  obtain ⟨hx,hy⟩ := flat c (fun _ => e)
  have hk : (1:ℝ)/2 ∈ Icc (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  obtain ⟨hu,hv⟩ := low_range (s := 1/2) (by norm_num)
  exact transfer (switch_near z hx hi) (fixed_near hk z' e hy hi)
    ((h.calibrated c (fun _ => e)).split hx hu.le hv) (by linarith)

structure Report (w r : ℝ) (I : Finset ℕ) (σ τ : ℝ → ℂ) : Prop extends Signal w r I σ τ where
  blind : Blind w r I σ τ

theorem Signal.report {A C x y : ℝ} {b : Logbook A C x} {a : Logbook A C y}
    {g : Weaver.Metric} {f : Axes b} {j : Axes a} (h : Signal w r I (f.signal g) (j.signal g))
    (z : Readings g f) (z' : Readings g j) (hr : 0 < r) (hu : r < 1) (ht : 17*r ≤ t) :
    Report w t I (f.signal g) (j.signal g) := by
  have hv : r ≤ t := by linarith
  refine ⟨⟨fun c e => (h.calibrated c e).mono hv,?_⟩,
    h.blind z z' hr.le (h.nonempty hu) ht⟩
  intro c e
  obtain ⟨ha,hb,hc⟩ := h.sorted c e
  exact ⟨ha.mono hv,hb.trans hv,fun s hs t ht => (hc s hs t ht).trans (by linarith)⟩


theorem Blind.error (h : Blind w t I σ τ) (c e : ℕ → Cut) (hs : s ∈ Ioc (0:ℝ) (1/2)) :
    |shared I (raw σ c) (raw τ e) s - (1-w)| ≤
      (2*log 2*s^2/3+t)/(s*(1-s)) := by
  have hd : 0 < s*(1-s) := mul_pos hs.1 (by linarith [hs.2])
  rw [shared,div_sub' hd.ne',abs_div,abs_of_pos hd]
  refine div_le_div_of_nonneg_right ?_ hd.le
  rw [sub_sub,show s^2+s*(1-s)*(1-w) = (1-w)*s+w*s^2 by ring]
  exact (h.both c e s hs).trans (by linarith only [(loss_range hs.1).2])

theorem Blind.fine {ρ : ℝ} (h : Blind w t I σ τ) (c e : ℕ → Cut)
    (hs : s ∈ Ioc (0:ℝ) (1/2)) (hk : s ≤ ρ/4) (ht : t ≤ ρ*s/4) :
    |shared I (raw σ c) (raw τ e) s - (1-w)| < ρ := by
  have hr : 0 < ρ := by linarith [hs.1]
  have hl : 2*log 2/3 < 1 := by linarith only [Real.log_two_lt_d9]
  refine lt_of_le_of_lt (h.error c e hs) ((div_lt_iff₀
    (mul_pos hs.1 (show 0 < 1-s by linarith [hs.2]))).mpr ?_)
  linarith only [ht,mul_lt_mul_of_pos_right hl (sq_pos_of_pos hs.1),
    mul_le_mul_of_nonneg_right hk hs.1.le,mul_le_mul_of_nonneg_left hs.2 (mul_pos hr hs.1).le]

theorem Blind.separate (h : Blind w t I σ τ) (c e : ℕ → Cut) (ht : t ≤ 1/256) :
    (w ≤ 1/64 → 3/8 < common I (raw σ c) (raw τ e) (1/2)) ∧
    (63/64 ≤ w → common I (raw σ c) (raw τ e) (1/2) < 3/8) := by
  obtain ⟨hl,hu⟩ := abs_le.mp (h.both c e (1/2) ⟨by norm_num,le_rfl⟩)
  have hh := (loss_range (s := 1/2) (by norm_num)).2
  constructor <;> intro <;> linarith [Real.log_two_lt_d9]

end
end Tidal.Percentile
