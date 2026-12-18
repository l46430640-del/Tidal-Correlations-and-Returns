import Tidal.Warning.Distortion

open Set Filter Topology Real MeasureTheory
namespace Tidal.Warning
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Cluster
variable {v : ℕ → Bool} {s n a : ℕ} {b : Bool}
  {d c A T V l ε σ : ℝ} {E : Set ℝ} {f : ℝ → ℝ} {D : Fin (2+1) → Set ℝ}

def share (v : ℕ → Bool) (s : ℕ) (b : Bool) (d : ℝ) :=
  ((1+d)⁻¹^2*phase.real (safe v s b d)-10760*d)/(1+d)

theorem share_limit (v : ℕ → Bool) (s : ℕ) (b : Bool) :
    Tendsto (share v s b) (𝓝[>] 0) (𝓝 (phase.real (zone v s b))) := by
  have ht : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := ht.const_add 1
  simpa only [share,add_zero,inv_one,one_pow,one_mul,mul_zero,sub_zero,div_one] using!
    ((((h.inv₀ (by norm_num)).pow 2).mul (safe_size v s b)).sub (ht.const_mul 10760)).div h
      (by norm_num)

def span (x : ℝ) (n : ℕ) (c : ℝ) := mesh x n/(3*c)

theorem span_mem {x : ℝ} (hc : 1 ≤ c) (n : ℕ) :
    span x n c ∈ Ioc (0:ℝ) (mesh x n) := by
  have hp := positive x n
  have hh := zero_lt_one.trans_le hc
  exact ⟨by unfold span; positivity,div_le_self hp.le (by linarith)⟩

theorem partner_size (hd : 0 < d) (hσ : Streak.side σ n = 1)
    (h : Scale.Supply V σ l E (D 0) f) (hc : 1 ≤ c) (he : Scale.Similar f l c d (D 0))
    (hr : Ready d (f l) A T a) (ha : a ≤ n) (hn : mesh (f l) a ≤ T*mesh (f l) n)
    (hm : ∀ j, Abundant (D j) 2 d (2*mesh (f l) n))
    (hf : Flat (f l) n d) (hx : gaussMap^[n] (f l) ≤ d) :
    ENNReal.ofReal (3*share v s b d*span (f l) n c) ≤
      volume (partners A T (safe v s b d) l a n f D) := by
  have hu := positive (f l) n
  have hp := zero_lt_one.trans_le hc
  by_cases hs : 0 ≤ share v s b d
  swap
  · have ht := (span_mem (x := f l) hc n).1
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht.le)]
    exact bot_le
  refine shared_steps h hd hu hm ?_ (flat_fan hd hf (fun _ ht =>
    ⟨ht.1.1.1,ht.1.1.2.trans (by norm_num)⟩)) (hr.loss ha hn _) ?_
      (show 0 ≤ (1+d)*c by positivity) ?_ ?_
  · intro y hy
    obtain ⟨he,hh⟩ := bounds h.chart.1 hσ hd h.point hx
      (fun _ ht => ⟨ht.2.1,ht.1.1.2⟩) hy
    rw [he]
    exact ⟨lt_trans (by positivity) hh.1,by linarith only [hh.2,hu]⟩
  · have := (span_mem (x := f l) hc n).1
    positivity
  · have hh : (1+d)*c*(3*share v s b d*span (f l) n c) =
        ((1+d)⁻¹^2*phase.real (safe v s b d)-10760*d)*mesh (f l) n := by
      unfold span share
      field_simp
    rw [hh]
    linarith only [mul_pos hd hu]
  exact fun x hx _ y hy _ => (he _ (mem_insert_of_mem _ hx) _ (mem_insert_of_mem _ hy)).2

theorem step_size (hd : 0 < d) (hσ : Streak.side σ n = 1)
    (h : Scale.Supply V σ l E (D 0) f) (hc : 1 ≤ c) (he : Scale.Similar f l c d (D 0))
    (hx : gaussMap^[n] (f l) ≤ d)
    (ht : ε ∈ partners A T (safe v s b d) l a n f D) :
    ε ∈ Ioo (d*mesh (f l) n) (span (f l) n c) := by
  have hu := (bounds h.chart.1 hσ hd h.point hx
    (C := safe v s b d) (fun _ hh => ⟨hh.2.1,hh.1.1.2⟩) ht.2.2.1).2
  have hv := (h.chart.bounds h.base (h.allowed _ (ht.2.1 0))).2
  have hl := (he ε (mem_insert_of_mem _ (ht.2.1 0)) 0 (mem_insert ..)).1
  rw [sub_zero,add_zero,abs_of_pos ht.1.1] at hl
  rw [add_sub_cancel_left,abs_of_pos ht.1.1] at hv
  refine ⟨?_,?_⟩
  · linarith only [hv,hu.1]
  rw [span,lt_div_iff₀ (by linarith)]
  linarith only [hl,hu.2]

end
end Tidal.Warning
