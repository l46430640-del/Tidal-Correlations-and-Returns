import Tidal.Transits.Record
import Tidal.Ranks.Patterns

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {o : Orbit} {i j : ℕ} {C τ t u v θ z d δ x y : ℝ}
variable {γ ψ : ℝ → ℝ} {b : Bool}

open BianchiIX Ranks

def block (k : ℕ) (X : ℕ → ℝ) (n : ℕ) : Fin k → ℝ :=
  fun j => X (n+j)

def orbit (k : ℕ) (x : ℝ) : Fin k → ℝ := fun j => gaussMap^[j.val] x

def empirical (k : ℕ) (X : ℕ → ℝ) (F : (Fin k → ℝ) → ℝ) (N : ℕ) :=
  (∑ i ∈ Finset.range N, F (block k X i))/N

def Gauss (X : ℕ → ℝ) : Prop :=
  ∀ k, ∀ F : (Fin k → ℝ) → ℝ, Measurable F → (∃ M, ∀ w, |F w| ≤ M) →
    (∀ᵐ z ∂gaussMeasure, ContinuousAt F (orbit k z)) →
    Tendsto (empirical k X F) atTop (𝓝 (∫ z, F (orbit k z) ∂gaussMeasure))

theorem blocks {X : ℕ → ℝ} (hx : Generic.Standard x) (h : Follows x X) : Gauss X := by
  obtain ⟨_,hp⟩ := hx.exists_pair
  rintro k F hm ⟨M,hb⟩ hc
  let f : Ranks.Window k → (Fin k → ℝ) := fun w j => (w j).1
  have hf : Continuous f := continuous_pi fun j => (continuous_apply j).fst
  have hi : Measurable (fun z => F (orbit k z)) :=
    hm.comp (measurable_pi_lambda _ fun _ => measurable_gaussMap.iterate _)
  rw [← fst_diag] at hc ⊢
  rw [integral_map measurable_fst.aemeasurable hi.aestronglyMeasurable]
  have ha : ∀ᵐ p ∂Ranks.diagonal, ContinuousAt (F ∘ f) (ideal k p) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hc] with p he
    exact (show ContinuousAt F (f (ideal k p)) from he).comp hf.continuousAt
  apply ((hp.continuous.diag all_matched).limit h h (fun w => hb (f w)) ha).congr
  intro n
  have he (i : ℕ) : f (Ranks.sample k X X allEntries allEntries n i) = block k X i := by
    funext j
    simp only [f,Ranks.sample,all_indices,block]
  simp only [Ranks.average,he,empirical,
    show (allEntries n).card = n from Finset.card_range _]

end
end Tidal.Transits
