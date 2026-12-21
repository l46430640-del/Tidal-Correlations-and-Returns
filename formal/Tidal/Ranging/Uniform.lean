import Tidal.Cost.Intermediate

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ranging
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C t u v d K δ θ x y : ℝ}
variable {s : Scale ℕ}

structure ScaleAt (s : Scale ℕ) (T : ℕ → ℝ) : Prop where
  sub : ↑s.u ≤ (atTop : Filter ℕ)
  small : ∀ᶠ i in s.u, s.height i ≤ Flux.Xi (T i)
  reads : ∃ v, Read s T v

/-- A counterexample sequence with diverging demanded constants
would already contradict control at a single intermediate scale. -/
theorem uniform {α : Type} {T : α → ℝ} {R : α → ℝ → Prop}
    (hm : ∀ w, Monotone (R w))
    (h : ∀ w : ℕ → α, Tendsto (T ∘ w) atTop atTop →
      ∀ s, ScaleAt s (T ∘ w) → ∀ᶠ i in s.u, R (w i) (10*s.height i)) :
    ∃ K > 0, ∃ A, ∀ w, A ≤ T w → R w (K*log (T w)) := by
  by_contra! hb
  choose w ht hr using fun i : ℕ => hb ((i:ℝ)+1) (by positivity) ((i:ℝ)+2)
  have he : Tendsto (T ∘ w) atTop atTop :=
    tendsto_atTop_mono ht (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hl (i : ℕ) : 0 < log (T (w i)) := log_pos (by linarith [ht i,Nat.cast_nonneg (α := ℝ) i])
  obtain ⟨K,hK,hk⟩ := Cost.logarithmic (f := fun i : ℕ => ((i:ℝ)+1)*log (T (w i))/10) he (by
    intro s hu hs hv
    filter_upwards [h w he s ⟨hu,hs,hv⟩] with i hi
    rw [abs_of_nonneg (by have := hl i; positivity)]
    exact lt_of_not_ge fun hn => hr i (hm _ (by linarith only [hn]) hi))
  obtain ⟨i,hi,hg⟩ := (hk.and (tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (10*K)))).exists
  rw [Function.comp_apply] at hi
  exact (not_lt.mpr ((le_abs_self _).trans hi))
    (by linarith only [mul_lt_mul_of_pos_right hg (hl i),hl i])

end
end Tidal.Ranging
