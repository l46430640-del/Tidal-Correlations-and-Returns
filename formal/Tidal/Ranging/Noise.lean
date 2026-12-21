import Tidal.Ranging.Bounds

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ranging
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C t u v d K δ θ x y : ℝ}
variable {s : Scale ℕ}

namespace Point
open Letter.Tilt Sharp
variable {p : Point C δ} {w : ℕ → Point C δ} {σ : ℕ → ℂ}

theorem noisy (ht : Tendsto (date ∘ w) atTop atTop) (hs : ScaleAt s (date ∘ w))
    (hd : 0 < δ) (σ : ℕ → ℂ) :
    ∀ᶠ i in s.u, weight (σ i)*|spread (σ i)-(w i).shape| ≤ exp (10*s.height i)*(w i).loss (σ i) := by
  obtain ⟨hc,hf⟩ := locate ht hs hd
  let G i := (w i).loss (σ i)
  let μ i := min (budget s w i) (-log (G i)-s.height i)
  have hg (i) : 0 < G i := loss_pos ..
  rcases s.u.em (fun i => s.height i ≤ μ i) with h|h
  · have hh := h.mono fun i hi => And.intro hi (show μ i ≤ budget s w i from min_le_left ..)
    have he : ∀ᶠ i in s.u, ‖σ i-(w i).value‖ ≤ exp (-(μ i+s.height i)) := by
      filter_upwards with i
      refine le_trans (le_add_of_nonneg_left (exp_pos _).le : ‖σ i-(w i).value‖ ≤ G i) ?_
      apply (log_le_iff_le_exp (hg i)).mp
      have ht : μ i ≤ -log (G i)-s.height i := min_le_right ..
      linarith only [ht]
    have hy : CFast s μ (fun i => σ i-(w i).value) := parts.mpr
      ⟨.of_bound (he.mono fun _ e => (Complex.abs_re_le_norm _).trans e),
        .of_bound (he.mono fun _ e => (Complex.abs_im_le_norm _).trans e)⟩
    filter_upwards [(hf hh hy).2.estimate,s.top.eventually (eventually_gt_atTop 0)] with i hi hp
    apply ((mul_le_of_le_one_left (abs_nonneg _) (weight_bounds (σ i)).2).trans hi).trans
    change exp (-μ i) ≤ exp (10*s.height i)*G i
    rcases min_choice (budget s w i) (-log (G i)-s.height i) with e|e
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (norm_nonneg _) : exp (-2*(w i).floor) ≤ G i) (exp_pos _).le)
      rw [show μ i = _ from e,← exp_add,exp_le_exp,budget]
      linarith only [hp]
    rw [show μ i = _ from e,← log_le_log_iff (exp_pos _) (mul_pos (exp_pos _) (hg i)),
      log_mul (exp_pos _).ne' (hg i).ne',log_exp,log_exp]
    linarith only [hp]
  filter_upwards [h,hc,s.top.eventually (eventually_ge_atTop 1)] with i hi hh hp
  exact coarse hp hh.2.2 (lt_of_not_ge fun hn => hi (le_min hh.2.1 hn))

theorem polynomial (C : ℝ) (hd : 0 < δ) :
    ∃ K > 0, ∃ A, ∀ p : Point C δ, A ≤ p.date → ∀ σ, Bound p σ (K*log p.date) := by
  obtain ⟨K,hK,A,h⟩ := uniform (α := Point C δ × ℂ) (T := date ∘ Prod.fst)
    (R := fun z => Bound z.1 z.2) (fun _ => monotone ..) (by
      intro z ht s hs
      filter_upwards [noiseless (w := Prod.fst ∘ z) ht hs hd,
        noisy (w := Prod.fst ∘ z) ht hs hd (Prod.snd ∘ z)] with i hi hh
      exact ⟨hi.1,hi.2.1,hi.2.2,hh⟩)
  exact ⟨K,hK,A,fun p hp σ => h (p,σ) hp⟩

end Point

end
end Tidal.Ranging
