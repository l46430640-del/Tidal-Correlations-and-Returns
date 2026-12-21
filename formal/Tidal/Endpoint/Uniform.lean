import Tidal.Endpoint.Settles
import Mathlib.Analysis.Matrix.Normed

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Endpoint
noncomputable section
open scoped NNReal

open Tidal.Frame LocalWave Strip Tides
open scoped Matrix
variable {q g n b x : ℝ} {w : Wave}
variable {K : Set ℝ} {v N : ℝ → ℝ}
open scoped Matrix.Norms.Frobenius

structure Nonflat (w : Wave) (K : Set ℝ) (v : ℝ → ℝ) : Prop where
  expansion_limit : TendstoUniformlyOn (fun t x => expansion (sample w t x))
    (fun x => exponents (v x)) atTop K
  full_limit : TendstoUniformlyOn (fun t x => tidal (sample w t x))
    (fun x => diagonal (v x)) atTop K
  norm_pos : ∀ x ∈ K, 0 < Real.sqrt (8*Ranks.Kasner (v x)/27)
  electric_limit : TendstoUniformlyOn (fun t x => electric (sample w t x))
    (fun x => Real.sqrt (8*Ranks.Kasner (v x)/27)) atTop K
  magnetic_limit : TendstoUniformlyOn (fun t x => magnetic (sample w t x))
    (fun _ => 0) atTop K
  speciality : TendstoUniformlyOn (fun t x => index (sample w t x))
    (fun x => (Ranks.Kasner (v x):ℂ)) atTop K
  quiet : ∀ᶠ t in atTop, ∀ x ∈ K, 0 < w.y t x .w ∧
      Matrix.trace (tidal (sample w t x) ^ 2) ≠ 0 ∧ (index (sample w t x)).re ∈ Ioo (0:ℝ) 1

theorem Settles.nonflat (h : Settles w K v N b) : Nonflat w K v := by
  have hp x hx := one_pos.trans (h.ordered x hx)
  refine ⟨?_,?_,?_,?_,?_,?_,h.eventually_inside⟩
  · simpa only [exponents_eq] using! h.uniform expansion fun _ _ => expansion_continuous.continuousAt
  · simpa only [diagonal_eq] using! h.uniform tidal fun _ _ => tidal_continuous.continuousAt
  · intro x hx
    have ht := (shape (h.ordered x hx)).1
    positivity
  · have hf := h.uniform electric fun _ _ => electric_continuous.continuousAt
    exact hf.congr_right fun x hx => electric_eq (hp x hx)
  · simpa only [magnetic_eq] using! h.uniform magnetic fun _ _ => magnetic_continuous.continuousAt
  · have hf := h.uniform index fun x hx => index_continuous (nonzero (h.ordered x hx))
    exact hf.congr_right fun x hx => index_eq (hp x hx)

end
end Tidal.Endpoint
