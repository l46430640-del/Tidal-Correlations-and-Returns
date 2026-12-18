import Tidal.Cluster.Double
import Tidal.Cluster.Many

open Set Filter Topology Real MeasureTheory
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

variable {S : Set ℝ} {f : ℝ → ℝ} {K V σ : ℝ}

/-- A common set of amplitudes with outer fraction at least 99.6 percent
of the matched word mass, retaining the exact length split. -/
theorem two (hf : Fiber S f K) (hc : Scale.Calibrated V σ S f)
    (herr : Scale.error V ≤ 1/100000) (hb : ∀ l ∈ S, Base (f l)) (w s : ℕ) (z : ℕ → Bool)
    (hend : s = 0 ∨ z (s-1) = true) :
    ∀ E ⊆ S, 0 < volume E → ∀ D : ℝ → Set ℝ,
      (∀ l ∈ E, RightFull (D l)) → (∀ l ∈ E, ∀ ε ∈ D l, l+ε ∈ S) →
      (∀ l ∈ E, ∀ ε ∈ D l, First (differs (f l) (f (l+ε))) (gap (f l) (f (l+ε)))) →
      ∀ u : ℝ, u ≤ 2*((w:ℝ)+Spelling.tally z s+1) → ∀ b : ℝ, ∀ R : ℕ, 1 < R → ∀ v > 0, ∀ n₀ : ℕ,
      ∃ a ≥ n₀, ∃ x, Base x ∧ ∃ U ∈ Ioo (0:ℝ) v, ∃ J : Set ℝ, ENNReal.ofReal (249/250*Spelling.mass z s*U) ≤ volume J ∧
        ∃ l : Fin 2 → ℝ, (∀ j, l j ∈ E) ∧ ∀ ε ∈ J, ε ∈ Icc (U/65536) U ∧
          (∀ j, ε ∈ D (l j)) ∧ Double R s w u b ε x l f a := by
  obtain ⟨hd,δ,C,hlane⟩ := bands z s
  intro E he hp D hD hS hgap u hu b R hR v hv n₀
  let k := w+Spelling.tally z s
  obtain ⟨H,a,hj',x,hx,hg,hσ',h,h₀,hz,l,hl,hl',ha',ht'⟩ :=
    stage hf hc w s 1 z hend hd hlane.pos hlane.le E he hp D hD hS u hu b R hR v hv n₀
  have hn' : a+w < a+w+(s+1) := by omega
  have hh := (ha' 0).1.mono hn'.le
  have hh' := (ha' 0).1.mono h.le
  have hd' := (h.toBlock.copy hx.typical.1 (hl' 0).point (ha' 0).1).tall hn'
  let J := partners (grid R k H) (target k H) C (l 0) a (a+w) f (D ∘ l)
  have hU := positive x (a+w)
  obtain ⟨hp',hu'⟩ := span_bounds (hl' 0).point (a+w)
  rw [← same_mesh hh] at hu'
  refine ⟨a,hj',x,hx,span (f (l 0)) (a+w),⟨hp',by linarith⟩,J,?_,l,hl,?_⟩
  swap
  · intro ε hε
    obtain ⟨ht,hh⟩ := double hR hc herr hb (D := D ∘ l) hl' hx ha' h h₀ hlane hσ' hz hε
      (fun j => hgap _ (hl j) _ (hε.2.1 j))
    exact ⟨⟨by linarith only [ht.1,hU,hu'],ht.2⟩,hh⟩
  refine hlane.partners (D := D ∘ l) hσ' (hl' 0) herr hd.1 (h₀.move hh') (Nat.le_add_right ..)
    (by rw [← same_mesh hh',← same_mesh hh]; exact h.scale hn') ?_ hd'
  intro j
  rw [← same_mesh hh]
  exact ht' j

end
end Tidal.Cluster
