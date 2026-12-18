import Tidal.Scan.Experiment
import Tidal.Science.Realign
import Tidal.Science.Removals
import Tidal.Subsequence.Turns

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open scoped Classical
open Subsequence (price)
open Crossover (horizon ramp m)

namespace Scan

/-- Ordered realignment with independent omissions, including the cost
of making two records agree exactly and the loss after their first split. -/
structure EditLaw (D : Set ℝ) (u v : ℝ → ℕ → Bool) : Prop where
  bounds : 1/10 < price ∧ price < 2/7
  fixed : ∀ ε ∈ D, Tendsto (removalRate (u ε) (v ε)) atTop (𝓝 price)
  curve : TendstoUniformlyOn
    (fun ε n => removalRate (u ε) (v ε) n - price*(2*ramp (horizon ε) n))
    (fun _ => 0) (𝓝[D] 0) (Ioi 0)
  sparse : ∀ q : ℕ → ℕ, Tendsto (fun n => (q n:ℝ)/n) atTop (𝓝 0) →
    TendstoUniformlyOn (fun ε n => best (u ε) (v ε) n (q n) - ramp (horizon ε) n)
      (fun _ => 0) (𝓝[D] 0) (Ioi 0)
  tail : ∀ δ > 0, ∃ K > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ n : ℕ,
    |(removals (u ε) (v ε) (initial (u ε) (v ε)+n):ℝ)-price*n| ≤ δ*n+K*log (m ε)
  postpone : ∃ K > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ n : ℕ, ∀ s ⊆ Finset.range n,
    ∀ t ⊆ Finset.range n, s.card = t.card →
      (n:ℝ) ≤ initial (u ε) (v ε) + 10*((n:ℝ)-s.card+errors (u ε) (v ε) n s t) + K*log (m ε)

variable {u v : ℝ → ℕ → Bool} {D : Set ℝ}

/-- Any moving cutoff, with no lower bound on the length of the list. -/
theorem EditLaw.stopping (h : EditLaw D u v) (hs : Test D u v)
    {ι : Type*} {l : Filter ι} {e : ι → ℝ} {N : ι → ℕ} {a : ℝ}
    (he : Tendsto e l (𝓝[D] 0))
    (hf : Tendsto (fun i => fraction (u (e i)) (v (e i)) (N i)) l (𝓝 a))
    {q : ℕ → ℕ} (hq : Tendsto (fun n => (q n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun i => best (u (e i)) (v (e i)) (N i) (q (N i))) l (𝓝 a) ∧
    Tendsto (fun i => removalRate (u (e i)) (v (e i)) (N i)) l (𝓝 (price*(2*a))) := by
  let R i := if N i = 0 then 0 else ramp (horizon (e i)) (N i)
  have move {F G : ℝ → ℕ → ℝ} (h0 : ∀ ε, F ε 0 = 0)
      (h : TendstoUniformlyOn (fun ε n => F ε n - G ε n)
        (fun _ => 0) (𝓝[D] 0) (Ioi 0)) :
      Tendsto (fun i => F (e i) (N i) - (if N i = 0 then 0 else G (e i) (N i))) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [he.eventually (Metric.tendstoUniformlyOn_iff.mp h δ hδ)] with i hi
    split
    next h' => simp [h',h0,hδ]
    next h' => rw [dist_comm]; exact hi _ (Nat.pos_of_ne_zero h')
  have hm : Tendsto (fun i => fraction (u (e i)) (v (e i)) (N i) - R i) l (𝓝 0) := by
    apply move (F := fun ε => fraction (u ε) (v ε)) (G := fun ε => ramp (horizon ε))
      (fun _ => by simp [fraction])
    simpa only [one_div,log_inv,ramp,horizon,m] using hs.curve
  have hr : Tendsto R l (𝓝 a) := by simpa using hf.sub hm
  have hz (ε : ℝ) : best (u ε) (v ε) 0 (q 0) = 0 := by
    rw [exact_iff,← minimum_deletions]
    exact ⟨∅,Finset.empty_subset _,∅,Finset.empty_subset _,rfl,by simp, by simp⟩
  refine ⟨?_,?_⟩
  · simpa [R] using (move hz (h.sparse q hq)).add hr
  have ht := move (F := fun ε => removalRate (u ε) (v ε))
    (fun _ => by simp [removalRate]) h.curve
  convert ht.add ((hr.const_mul 2).const_mul price) using 2
  · simp [R,mul_ite]
  simp

end Scan

variable {u v : ℝ → ℕ → Bool} {D : Set ℝ}

theorem Law.edits {A C x : ℝ} {Y : ℝ → ℝ} (h : Law x Y D)
    (b : Logbook A C x) (r : ∀ ε, Logbook A C (Y ε))
    (hu : ∀ ε, u ε = b.word) (hv : ∀ ε ∈ D, v ε = (r ε).word) :
    Scan.EditLaw D u v := by
  have hd : ∀ᶠ ε in 𝓝[D] 0, ε ∈ D := self_mem_nhdsWithin
  refine ⟨⟨Subsequence.one_tenth,Subsequence.two_sevenths⟩,?_,
    (h.removal_curve b r).congr ?_,fun q hq => (h.best b r hq).congr ?_,?_,?_⟩
  · intro ε hε
    rw [hu,hv ε hε]
    exact h.removal_limit b r ε hε
  · filter_upwards [hd] with ε hε n _
    rw [hu,hv ε hε]
  · filter_upwards [hd] with ε hε n _
    rw [hu,hv ε hε]
  · intro δ hδ
    obtain ⟨K,hK,ht⟩ := h.removal_after b r hδ
    refine ⟨K,hK,?_⟩
    filter_upwards [hd,ht] with ε hε he
    rw [hu,hv ε hε]
    exact he
  obtain ⟨K,hK,ht⟩ := h.postpone b r
  refine ⟨K,hK,?_⟩
  filter_upwards [hd,ht] with ε hε he
  rw [hu,hv ε hε]
  exact he

open Selection Timing

variable {δ d C σ l c x y : ℝ} {w : ℕ → ℕ → ℝ}
  {f : Flux.Base} {a t : Particle.Velocity} {p : Family δ d C σ l c f D}
  {b : Logbook (f 0) C (Selection.record f l)}
  {r : ∀ ε, Logbook (f 0) C (phases f l D ε)}

theorem Family.Pairing.edits (z : p.Pairing w x y a t b r)
    (left : ℝ → Axes b) (right : ∀ ε, Axes (r ε))
    (j k : ℝ → ℕ → Scan.Cut) :
    let U ε := Scan.word ((left ε).signal (p.world ε).g) (j ε)
    let V ε := Scan.word ((right ε).signal (p.world ε).g) (k ε)
    Scan.EditLaw D U V :=
  p.selection.law.edits b r (fun ε => (z.here_all ε _).bits _)
    (fun ε hε => (z.there_all ε (.inr hε) _).bits _)

theorem Family.Pairing.cutoff_edits (z : p.Pairing w x y a t b r)
    {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ) (o : Instrument)
    {q : ℕ → ℕ} (hq : Tendsto (fun n => (q n:ℝ)/n) atTop (𝓝 0)) :
    let c L := r (amplitude ρ L)
    let N L := paired b (c L) τ L o
    Tendsto (fun L => Scan.best b.word (c L).word (N L) (q (N L)))
      (allowed ρ D) (𝓝 (max (1-ρ) 0/2)) ∧
    Tendsto (fun L => Scan.removalRate b.word (c L).word (N L))
      (allowed ρ D) (𝓝 (price*max (1-ρ) 0)) := by
  have hs := Scan.test z.statistics z.quantitative
    (u := fun _ => b.word) (v := fun ε => (r ε).word) (fun _ => rfl) (fun _ _ => rfl)
  have he := p.selection.law.edits b r
    (u := fun _ => b.word) (v := fun ε => (r ε).word) (fun _ => rfl) (fun _ _ => rfl)
  have hf := (z.quantitative.cutoff τ hτ o ρ hρ).2.2.2.2
  have ht := he.stopping hs (N := fun L => paired b (r (amplitude ρ L)) τ L o)
    (a := max (1-ρ) 0/2) (move hρ) hf hq
  rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht

end
end Tidal.Letter
