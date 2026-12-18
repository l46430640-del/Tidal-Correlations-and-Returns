import Tidal.Assembly.Minimax
import Tidal.Cluster.Many

open Set Filter Topology Real
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped ENNReal
open Cluster (budget)

variable {δ d C σ B η Z ε x y : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ} {a n t R : ℕ} {l : S}

structure Candidate (N : Assembly δ d C σ u S) (R : ℕ) (B η ε Z x y : ℝ)
    (l : S) (a n t : ℕ) : Prop where
  step : ε ∈ N.changes l
  splits : N.Splits l ε
  positions : N.positions l ε = (t,n)
  calibrated : 2*log (m ε) ≤ a
  past : Rival.History x y a
  here : Displays R (u 0) C (Data.margin d) B η ε Z x (Selection.record u l) a
  there : Displays R (u 0) C (Data.margin d) B η ε Z y (Selection.record u (N.rate l ε)) a
  signals : N.Inputs R l ε Z x y a

theorem Aligned.candidate (h : N.Aligned w) (he : ε ∈ N.changes l)
    (hx : Point x) (hy : Point y) (ha' : 2*log (m ε) ≤ a)
    (ht : Rival.Trial (u 0) C (Data.margin d) B η σ ε (Selection.record u l)
      (Selection.record u (N.rate l ε)))
    (ho : Cluster.Option R Z ε x y (Selection.record u l)
      (Selection.record u (N.rate l ε)) a n t) :
    N.Candidate R B η ε Z x y l a n t := by
  have ha : Displays R (u 0) C (Data.margin d) B η ε Z x (Selection.record u l) a :=
    ⟨ho.left.history,fun i hi hm P hp => ho.left.sample i hi P
      (ht.sampled i (by rw [ho.count]; exact hi.trans ho.early) hm _ (by simp) _ hp)⟩
  have hb : Displays R (u 0) C (Data.margin d) B η ε Z y (Selection.record u (N.rate l ε)) a :=
    ⟨ho.right.history,fun i hi hm P hp => ho.right.sample i hi P
      (ht.sampled i (by rw [ho.count]; exact hi.trans ho.early) hm _ (by simp) _ hp)⟩
  exact ⟨he,h.splits he ht.bits ht.counts,Prod.ext ho.date ho.count,ha',
    ho.across,ha,hb,h.inputs he hx hy ha hb⟩

/-- At every fixed multiple of the second logarithm, a single transcript
allows arbitrarily many consecutive dates of the bit split. The date of
the length split and the amplitude can both be given to the observer. -/
def Delay (N : Assembly δ d C σ u S) :=
  ∀ r s q : ℕ, ∀ z : ℕ → Bool, (s = 0 ∨ z (s-1) = true) → ∀ E ⊆ S, 0 < volume E → ∀ D : ℝ → Set ℝ,
    (∀ l ∈ E, RightFull (D l)) → ∀ B, ∀ η > 0, ∀ c : ℝ, c ≤ 2*((r:ℝ)+Spelling.tally z s+1) →
    ∀ b : ℝ, ∀ R : ℕ, 1 < R → ∀ v > 0, ∀ n₀ : ℕ,
    ∃ n ≥ n₀, ∃ U ∈ Ioo (0:ℝ) v, ∃ J : Set ℝ, ENNReal.ofReal (Cluster.portion (Spelling.mass z s) q*U) ≤ volume J ∧
    ∃ l : Fin (q+1) → S, (∀ j, (l j).val ∈ E) ∧ ∃ x, ∀ ε ∈ J,
      ε ∈ Icc (U/2048) U ∧ exp 1 ≤ m ε ∧ (∀ j, ε ∈ D (l j)) ∧
      let Z := budget c b ε
      (r = 0 → ∀ i j, |(l i).val-(l j).val| ≤ ε*exp (-Z)) ∧
      ∃ y, ∀ j, N.Candidate R B η ε Z x y (l j) n (n+r) (n+r+(s+1)+j.val)

theorem Aligned.delay (h : N.Aligned w) (hc : N.Precision)
    (hm : MeasurableSet S) (hs : S ⊆ Selection.selected C σ u)
    (hf : Selection.Family C σ u) : N.Delay := by
  intro r s q z hend
  have hb (l) (hl : l ∈ S) : Base (Selection.record u l) :=
    (N.model 0 ⟨l,hl⟩).selection.law.base
  have hq := Cluster.many (Watch.restrict hf.fiber hs hm) hc.chart hb r s q z hend
  intro E he hp D hd B η hη c hv b R hR v hv' n₀
  obtain ⟨V,hV,ht⟩ := h.test_steps hc he hd B hη
  have hS (l) (hl : l ∈ E) (ε) (hε : ε ∈ V l) : l+ε ∈ S := by
    let a : S := ⟨l,he hl⟩
    exact N.rate_mem (ht a ε hε).2.1 ▸ (N.rate a ε).2
  obtain ⟨n,hn,x,hx,U,hU,J,hJ,l,hl,hh⟩ := hq E he hp V hV hS c hv b R hR v hv' n₀
  let a (j) : S := ⟨l j,he (hl j)⟩
  refine ⟨n,hn,U,hU,J,hJ,a,hl,x,?_⟩
  intro ε hε
  obtain ⟨ha,hD,hr⟩ := hh _ hε
  have ht' (j) := ht (a j) ε (hD j)
  refine ⟨ha,hr.late,fun j => (ht' j).1,hr.narrow,
    Selection.record u (N.rate (a 0) ε),?_⟩
  intro j
  refine h.candidate (ht' j).2.1 hx.typical.1
    (hb _ (N.rate (a 0) ε).2).typical.1 hr.ready (ht' j).2.2 ?_
  rw [N.rate_mem (ht' j).2.1,N.rate_mem (ht' 0).2.1]
  exact hr.options j

end
end Tidal.Letter.Assembly
