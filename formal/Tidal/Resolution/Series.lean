import Tidal.Resolution.Choice

open Set Filter Topology Real
namespace Tidal.Resolution
noncomputable section
open BianchiIX Entropy MeasureTheory
open Deviation (bit median Agree)
open Letter (bits)
open Crossover (size size_pos log_size_pos First)
open scoped Classical ENNReal
open Echo (Legal graft)
open Metric (closedBall mem_closedBall)

variable {E : Set ℝ} {f : ℝ → ℝ} {K D : ℝ} {r : ℕ → ℝ}

theorem Jump.witness {x : ℝ} {n : ℕ}
    (h : Jump E f r D x n) :
    ∃ y ∈ E, x < y ∧ ∃ d : ℕ, 3 ≤ d ∧ D/r n < d ∧
      (Swap (f x) (f y) n d ∨ Swap (f y) (f x) n d) := by
  obtain ⟨d,hd,ht,h⟩ := h
  rcases h with ⟨y,hy,he,h⟩|⟨y,hy,he,w,hw,hl,u,hu,ha,hb⟩
  · exact ⟨y,hy,he,d,hd,ht,.inl h⟩
  exact ⟨y,hy,he,d,hd,ht,.inr ⟨w,hw,hl,u,hu,hb,ha⟩⟩

theorem small {x y : ℝ} {n d : ℕ}
    (h : Fiber E f K) (hx : x ∈ E) (hy : y ∈ E) (hr : Scale r)
    (hd : 0 < D) (hu : D/r n < d) {C : ℝ} (hc : 0 < C) (he : K < C*D^2)
    (ht : Q (f x) n ^ 2*|f x-f y| ≤ 1/(d:ℝ)^2) :
    Q (f x) n ^ 2*|x-y| < C*(r n)^2 := by
  have hk := h.constant
  have hp := (hr n).1
  rw [div_lt_iff₀ hp] at hu
  have h₀ := pos_of_mul_pos_left (hd.trans hu) hp.le
  calc
    _ ≤ K*(Q (f x) n ^ 2*|f x-f y|) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h.lower _ hx _ hy) (sq_nonneg _)
    _ ≤ K*(1/(d:ℝ)^2) := mul_le_mul_of_nonneg_left ht hk
    _ < _ := by
      rw [mul_one_div,div_lt_iff₀ (by positivity)]
      have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hu.le 2) hc.le
      linarith only [h₁,he]

theorem Swap.at_index {x y : ℝ} {n d : ℕ} (h : Swap x y n d) (hd : 3 ≤ d) :
    digit x n = d ∧ digit y n = d+1 := by
  obtain ⟨w,rfl,hw,u,hu,rfl,rfl⟩ := h
  have read (j : ℕ) (hj : 1 ≤ j) : digit (graft w [j] u) w.length = j := by
    change ⌊1/gaussMap^[w.length] (gaussWord w (Echo.add j u))⌋₊ = j
    rw [Deviation.cancel_word w hw (Echo.step hj hu).1]
    exact (Echo.step hj hu).2.1
  exact ⟨read _ (by omega),read _ (by omega)⟩

/-- The threshold is set in the units of the measured denominator.
A silent step changes only one count and leaves every bit unchanged. -/
def SmallSteps (E : Set ℝ) (r : ℕ → ℝ) (x : ℝ) (q : ℕ → ℝ)
    (U : ℕ → Bool) (L : ℕ → ℕ) (V : E → ℕ → Bool) (P : E → ℕ → ℕ) :=
  ∀ C > 0, ∀ δ > 0, ∃ᶠ n in atTop, ∃ y : E, (y:ℝ)-x ∈ Ioo 0 δ ∧
    q n ^ 2 * |x-y| < C*(r n)^2 ∧ 1/C < r n * L n ∧ 1/C < r n * P y n ∧
    Echo.Trace n 0 U (V y) L (P y)

theorem quiet (h : Fiber E f K) (hf : Measurable f) (hr : Scale r)
    (hs : ¬Summable r) :
    ∀ᵐ x ∂volume.restrict E, SmallSteps E r x (Q (f x)) (bits (f x)) (digit (f x))
      (fun y => bits (f y)) (fun y => digit (f y)) := by
  have hv := h.pull (ae_all_iff.mpr fun j : ℕ =>
    recur h hf hr hs (show 0 < (j:ℝ)+1 by positivity))
  filter_upwards [hv,ae_restrict_mem h.domain] with x hu hx C hC δ hδ
  obtain ⟨j,hj⟩ := exists_nat_gt (max (K/C) (1/C))
  let D : ℝ := j+1
  have hd : 0 < D := by unfold D; positivity
  have hl : 1/C < D := (max_lt_iff.mp hj).2.trans (lt_add_of_pos_right _ one_pos)
  have ht : K < C*D^2 := by
    have ha := (max_lt_iff.mp hj).1
    rw [div_lt_iff₀ hC] at ha
    have hu : (j:ℝ) ≤ D^2 := by unfold D; nlinarith
    linarith only [mul_le_mul_of_nonneg_left hu hC.le,ha]
  have hq := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (denom_top (f x))
  apply ((hu j x hx rfl).and_eventually
    (hq.eventually (eventually_ge_atTop (C/δ)))).mono
  rintro n ⟨ht',hv⟩
  obtain ⟨y,hy,hxy,d,hd',hd₁,hd₂⟩ := ht'.witness
  obtain ⟨hp,hs'⟩ := close (h.image _ hx) (h.image _ hy) hd₂ hd'
  have hm := small h hx hy hr hd hd₁ hC ht hs'
  have hh : 1/C < r n * d := by
    rw [mul_comm]
    exact hl.trans ((div_lt_iff₀ (hr n).1).mp hd₁)
  have hg : 1/C < r n * ((d:ℝ)+1) :=
    hh.trans (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ one_pos) (hr n).1)
  refine ⟨⟨y,hy⟩,⟨sub_pos.mpr hxy,?_⟩,hm,?_⟩
  · have hl : C ≤ Q (f x) n ^ 2 * δ := (div_le_iff₀ hδ).mp hv
    have hr' := pow_le_one₀ (hr n).1.le (hr n).2 (n := 2)
    rw [abs_of_neg (sub_neg.mpr hxy)] at hm
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (Q (f x) n))
    linarith only [hl,hm,mul_le_mul_of_nonneg_left hr' hC.le]
  dsimp only
  rcases hd₂ with h|h
  · obtain ⟨h₁,h₂⟩ := h.at_index hd'
    rw [h₁,h₂,Nat.cast_add,Nat.cast_one]
    exact ⟨hh,hg,hp⟩
  obtain ⟨h₁,h₂⟩ := h.at_index hd'
  rw [h₁,h₂,Nat.cast_add,Nat.cast_one]
  exact ⟨hg,hh,hp⟩

end
end Tidal.Resolution
