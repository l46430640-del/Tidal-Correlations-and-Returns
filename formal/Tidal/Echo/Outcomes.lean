import Tidal.Echo.Spectrum
import Tidal.Echo.Cantor
import Tidal.Scan.Experiment
import Tidal.Subsequence.Turns

open Set Filter Topology Real
namespace Tidal.Echo
noncomputable section
open BianchiIX MeasureTheory Entropy
open scoped Classical ENNReal

open Letter

/-- The claims are made about decoded records. The argument y of V and
L is the logarithmic expansion there; the amplitude is y-x. -/
structure Outcomes (E : Set ℝ) (x : ℝ) (U : ℕ → Bool) (D : ℕ → ℕ)
    (V : E → ℕ → Bool) (L : E → ℕ → ℕ) : Prop where
  usual : ∀ᵐ y ∂volume.restrict E, ∀ hy : y ∈ E,
    Tendsto (Scan.fraction U (V ⟨y,hy⟩)) atTop (𝓝 (1/2))
  single : ∀ N r : ℕ, ∀ δ > 0, ∃ ε ∈ Ioo 0 δ, ∃ hy : x+ε ∈ E, ∃ a > N,
    Trace a r U (V ⟨x+ε,hy⟩) D (L ⟨x+ε,hy⟩)
  hidden : ∀ b : ℕ → ℕ, Tendsto b atTop atTop → ∀ δ > 0,
    ∃ g : (ℕ → Bool) → ℝ, Continuous g ∧ Function.Injective g ∧
      ∀ u, g u ∈ Ioo 0 δ ∧ ∃ hy : x+g u ∈ E,
        Unseen b U (V ⟨x+g u,hy⟩) D (L ⟨x+g u,hy⟩) ∧
        ∃ᶠ n in atTop, D n ≠ L ⟨x+g u,hy⟩ n
  residual : ∃ S : Set E, IsGδ S ∧ Dense S ∧ ∀ y ∈ S,
    (∀ k : ℕ, MapClusterPt 0 atTop (Scan.fraction (fun i => U (i+k)) (V y))) ∧
    (∀ a ∈ Icc (0:ℝ) (1-2*Ranks.memory), MapClusterPt a atTop (Scan.fraction U (V y)))

variable {E : Set ℝ} {f : ℝ → ℝ} {x K : ℝ}

theorem outcomes (h : Alternatives E f x) (hx : x ∈ E) (hk : IsCompact E)
    (hf : Fiber E f K) (hc : ContinuousOn f E) (ht : ∀ y ∈ E, Crossover.Base (f y)) :
    Outcomes E x (bits (f x)) (digit (f x)) (fun y => bits (f y)) (fun y => digit (f y)) := by
  refine ⟨?_,?_,?_,?_⟩
  · filter_upwards [h.product] with y hy h'
    exact hy.joint.half
  · intro N r δ hδ
    obtain ⟨ε,he,hy,a,ha,hp⟩ := isolated (h.edit _ hx ⟨0,rfl⟩) N r hδ
    exact ⟨ε,he,hy,a,ha,hp⟩
  · intro b hb δ hδ
    obtain ⟨g,hg,hi,hq⟩ := silent hx h.edit hf hc ht hk hb hδ
    refine ⟨g,hg,hi,fun u => ?_⟩
    obtain ⟨he,hy,hz⟩ := hq u
    exact ⟨he,hy,hz⟩
  obtain ⟨S,hg,hd,hh⟩ := h.oscillates
  refine ⟨S,hg,hd,fun y hy => ⟨fun k => ?_,?_⟩⟩
  · rw [show (fun i => bits (f x) (i+k)) = bits (gaussMap^[k] (f x)) by
      funext i; simp [bits,Function.iterate_add_apply]]
    exact (hh _ hy).1 k
  rw [← Subsequence.turns]
  exact (hh _ hy).2

end
end Tidal.Echo
