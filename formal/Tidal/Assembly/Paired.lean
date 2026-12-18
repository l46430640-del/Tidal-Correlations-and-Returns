import Tidal.Assembly.Delay
import Tidal.Cluster.Two

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Cluster (budget)

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ}

/-- A common tape, the same known length date, and two different bit
dates. The earlier bit date is prescribed, the later one need not be. -/
def Paired (N : Assembly δ d C σ u S) :=
  ∀ r s : ℕ, ∀ z : ℕ → Bool, (s = 0 ∨ z (s-1) = true) → ∀ E ⊆ S, 0 < volume E → ∀ D : ℝ → Set ℝ,
    (∀ l ∈ E, RightFull (D l)) → ∀ B, ∀ η > 0, ∀ c : ℝ, c ≤ 2*((r:ℝ)+Spelling.tally z s+1) →
    ∀ b : ℝ, ∀ R : ℕ, 1 < R → ∀ v > 0, ∀ n₀ : ℕ,
    ∃ n ≥ n₀, ∃ U ∈ Ioo (0:ℝ) v, ∃ J : Set ℝ, ENNReal.ofReal (249/250*Spelling.mass z s*U) ≤ volume J ∧
    ∃ l : Fin 2 → S, (∀ j, (l j).val ∈ E) ∧ ∃ x, ∀ ε ∈ J,
      ε ∈ Icc (U/65536) U ∧ exp 1 ≤ m ε ∧ (∀ j, ε ∈ D (l j)) ∧
      let Z := budget c b ε
      (r = 0 → ∀ i j, |(l i).val-(l j).val| ≤ ε*exp (-Z)) ∧
      ∃ y, ∃ g : Fin 2 → ℕ, min (g 0) (g 1) = n+r+(s+1) ∧ g 0 ≠ g 1 ∧
         ∀ j, N.Candidate R B η ε Z x y (l j) n (n+r) (g j)

theorem Aligned.paired (h : N.Aligned w) (hc : N.Precision)
    (hm : MeasurableSet S) (hs : S ⊆ Selection.selected C σ u)
    (hf : Selection.Family C σ u) : N.Paired := by
  intro r s z hend
  have hb (l) (hl : l ∈ S) : Base (Selection.record u l) :=
    (N.model 0 ⟨l,hl⟩).selection.law.base
  have hq := Cluster.two (Watch.restrict hf.fiber hs hm) hc.chart hc.fine hb r s z hend
  intro E he hp D hd B η hη c hv b R hR v hv' n₀
  obtain ⟨V,hV,ht⟩ := h.test_steps hc he hd B hη
  have hS (l) (hl : l ∈ E) (ε) (hε : ε ∈ V l) : l+ε ∈ S := by
    let a : S := ⟨l,he hl⟩
    exact N.rate_mem (ht a ε hε).2.1 ▸ (N.rate a ε).2
  have hh (l) (hl : l ∈ E) (ε) (hε : ε ∈ V l) :
      First (differs (Selection.record u l) (Selection.record u (l+ε)))
        (gap (Selection.record u l) (Selection.record u (l+ε))) := by
    let a : S := ⟨l,he hl⟩
    obtain ⟨_,he,hr⟩ := ht a ε hε
    rw [← show (N.rate a ε).val = l+ε from N.rate_mem he]
    exact hr.bits
  obtain ⟨n,hn,x,hx,U,hU,J,hJ,l,hl,hh⟩ := hq E he hp V hV hS hh c hv b R hR v hv' n₀
  let a (j) : S := ⟨l j,he (hl j)⟩
  refine ⟨n,hn,U,hU,J,hJ,a,hl,x,?_⟩
  intro ε hε
  obtain ⟨ha,hD,hr⟩ := hh _ hε
  have ht' (j) := ht (a j) ε (hD j)
  obtain ⟨g,h₁,h₂,h₃⟩ := hr.options
  refine ⟨ha,hr.late,fun j => (ht' j).1,hr.narrow,
    Selection.record u (N.rate (a 0) ε),g,h₁,h₂,?_⟩
  intro j
  refine h.candidate (ht' j).2.1 hx.typical.1
    (hb _ (N.rate (a 0) ε).2).typical.1 hr.ready (ht' j).2.2 ?_
  rw [N.rate_mem (ht' j).2.1,N.rate_mem (ht' 0).2.1]
  exact h₃ j

end
end Tidal.Letter.Assembly
