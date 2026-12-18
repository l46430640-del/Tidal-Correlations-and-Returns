import Tidal.Assembly.Lower
import Tidal.Cluster.Fork
import Tidal.Cluster.Bracket

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter
noncomputable section
open BianchiIX Entropy Deviation Crossover
open Cluster (budget Order)
open scoped ENNReal

/-- Probabilities of the two alternatives in a binary decision.
Any remaining probability may be assigned to other answers. -/
structure Vote where
  chance : Fin 2 → ℝ
  nonneg : ∀ j, 0 ≤ chance j
  bounded : chance 0+chance 1 ≤ 1

/-- The rule knows ε, both histories and a date p, either the
earlier date or the bit date according to the experiment. -/
abbrev DecideFirst := ℝ → ℕ → ∀ n d, Tape n d → Tape n d → Vote

namespace Assembly

variable {δ d C σ B η Z ε x : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ} {l : S} {n p R : ℕ} {j : Fin 2}

abbrev Scenario := Fin 2 → ℕ → ℕ → ℕ → Prop

def earlier : Scenario := fun j i => Order j (i+1)

variable {Q : Scenario}

structure Alternative (N : Assembly δ d C σ u S) (Q : Scenario) (R : ℕ) (B η ε Z x : ℝ)
    (l : S) (n p : ℕ) (j : Fin 2) : Prop where
  step : ε ∈ N.changes l
  splits : N.Splits l ε
  outcome : Q j p (N.positions l ε).1 (N.positions l ε).2
  here : Displays R (u 0) C (Data.margin d) B η ε Z x (Selection.record u l) n
  there : Displays R (u 0) C (Data.margin d) B η ε Z x (Selection.record u (N.rate l ε)) n
  signals : N.Inputs R l ε Z x x n

theorem Aligned.alternative (h : N.Aligned w) (he : ε ∈ N.changes l) (hx : Point x)
    (ht : Rival.Trial (u 0) C (Data.margin d) B η σ ε (Selection.record u l)
      (Selection.record u (N.rate l ε))) (hi : n ≤ (N.positions l ε).2)
    (ho : Q j p (N.positions l ε).1 (N.positions l ε).2)
    (hl : Cluster.Fits R Z ε x (Selection.record u l) n)
    (hr : Cluster.Fits R Z ε x (Selection.record u (N.rate l ε)) n) :
    N.Alternative Q R B η ε Z x l n p j := by
  have ha : Displays R (u 0) C (Data.margin d) B η ε Z x (Selection.record u l) n :=
    ⟨hl.history,fun i ha hm P hp => hl.sample i ha P
      (ht.sampled i (ha.trans hi) hm _ (by simp) _ hp)⟩
  have hb : Displays R (u 0) C (Data.margin d) B η ε Z x (Selection.record u (N.rate l ε)) n :=
    ⟨hr.history,fun i ha hm P hp => hr.sample i ha P
      (ht.sampled i (ha.trans hi) hm _ (by simp) _ hp)⟩
  exact ⟨he,h.splits he ht.bits ht.counts,ho,ha,hb,h.inputs he hx hx ha hb⟩

def Binary (N : Assembly δ d C σ u S) (Q : Scenario) :=
  ∀ s : ℕ, ∀ E ⊆ S, 0 < volume E → ∀ D : ℝ → Set ℝ,
    (∀ l ∈ E, RightFull (D l)) → ∀ B, ∀ η > 0, ∀ c : ℝ, c ≤ 2*((s:ℝ)+1) →
    ∀ b : ℝ, ∀ R : ℕ, 1 < R → ∀ v > 0, ∀ α ∈ Ioo (0:ℝ) (1/2), ∀ n₀ : ℕ,
    ∃ n ≥ n₀, ∃ U ∈ Ioo (0:ℝ) v, ∃ J : Set ℝ, ENNReal.ofReal (2*(α*U)) ≤ volume J ∧
      ∃ l : Fin 2 → S, (∀ j, (l j).val ∈ E) ∧ ∃ x, ∀ ε ∈ J,
        ε ∈ Ioo (0:ℝ) U ∧ exp 1 ≤ m ε ∧ 2*log (m ε) ≤ n ∧ ∀ j, ε ∈ D (l j) ∧
          N.Alternative Q R B η ε (budget c b ε) x (l j) n (n+s) j

def Fork (N : Assembly δ d C σ u S) := N.Binary earlier

def Bracket (N : Assembly δ d C σ u S) := ∀ k, N.Binary (Cluster.Across k)

theorem Aligned.binary (h : N.Aligned w) (hc : N.Precision)
    (hm : MeasurableSet S) (hs : S ⊆ Selection.selected C σ u)
    (hf : Selection.Family C σ u) {r : ℝ} (hr : r ∈ Ioc (0:ℝ) (1/4096))
    (hq : Cluster.Choices σ r Q) (hsafe : ∀ j i g n, Q j i g n → i ≤ n) : N.Binary Q := by
  intro s E he hp D hd B η hη c hu b R hR v hv α ha n₀
  obtain ⟨V,hV,ht⟩ := h.test_steps hc he hd B hη
  obtain ⟨n,hn,x,hx,U,hU,J,hJ,l,hl,hh⟩ := Cluster.binary hr hq (Watch.restrict hf.fiber hs hm)
    hc.chart.1 s he hp hV hu b hR hv ha n₀
  let a j : S := ⟨l j,he (hl j)⟩
  refine ⟨n,hn,U,hU,J,hJ,a,hl,x,?_⟩
  intro ε hε
  obtain ⟨hi,hm,ha,hj⟩ := hh ε hε
  refine ⟨hi,hm,ha,fun j => ?_⟩
  obtain ⟨hd,he,hr⟩ := ht (a j) ε (hj j).1
  obtain ⟨ho,hl,hh⟩ := (hj j).2 _ _ _ _ _ _ hr
  exact ⟨hd,h.alternative he hx.typical.1 hr
    ((Nat.le_add_right ..).trans (hsafe _ _ _ _ ho)) ho hl hh⟩

theorem Aligned.fork (h : N.Aligned w) (hc : N.Precision)
    (hm : MeasurableSet S) (hs : S ⊆ Selection.selected C σ u)
    (hf : Selection.Family C σ u) : N.Fork := by
  apply h.binary hc hm hs hf (r := 1/4096) ⟨by norm_num,le_rfl⟩ (Cluster.orders hc.chart.1)
  intro j i g n ho
  unfold Order at ho
  split at ho <;> omega

/-- Even after fixing the bit date, the length date can straddle it
by an arbitrarily large amount. -/
theorem Aligned.bracket (h : N.Aligned w) (hc : N.Precision)
    (hm : MeasurableSet S) (hs : S ⊆ Selection.selected C σ u)
    (hf : Selection.Family C σ u) : N.Bracket := by
  intro k
  obtain ⟨r,hr,hq⟩ := Cluster.brackets hc.chart.1 k
  apply h.binary hc hm hs hf hr hq
  rintro j i g n ⟨_,ho⟩
  split at ho <;> omega

end Assembly
end
end Tidal.Letter
