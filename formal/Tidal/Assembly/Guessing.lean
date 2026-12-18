import Tidal.Assembly.Independent
import Tidal.Guess.Density
import Tidal.Guess.Alarm

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Cluster (budget)
open Bell (roundAt price)
open Spelling (peak peak_pos)

variable {δ d C σ c b B η α : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {R w k J : ℕ}

def shortCount (N : Assembly δ d C σ u S) (l : S) (ε : ℝ) :=
  Guess.short (Selection.record u l) (Selection.record u (N.rate l ε))

theorem Precision.shorter (h : N.Precision) (l : S) {r : ℝ}
    (hr : r ∈ Ioc (0:ℝ) (1/100000)) (hk : 0 < k) :
    volume (Ioo 0 r ∩ {ε | ε ∈ N.changes l ∧ k ≤ N.shortCount l ε}) ≤
      ENNReal.ofReal (4/5*peak k*r) := by
  refine (measure_mono ?_).trans (Guess.short_bound h.chart h.fine l.2 hr hk)
  rintro ε ⟨hi,he,hk⟩
  refine ⟨hi,?_,?_⟩
  · rw [← N.rate_mem he]
    exact (N.rate l ε).2
  rw [← N.rate_mem he]
  exact hk

/-- No amplitude or archive. The length date must be certified;
the bit date may be predicted one bit beyond the certificate. -/
def Guessing (N : Assembly δ d C σ u S) :=
  ∀ B, ∀ η > 0, ∃ J, ∀ w k : ℕ, 0 < k → ∀ c : ℝ, 2*((w:ℝ)+k) < c → ∀ b : ℝ,
    ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, ∀ α > 4/5*peak k,
      ∀ᶠ r in 𝓝[>] (0:ℝ), volume (Ioo 0 r ∩
        {ε | N.Strikes B η w (Guess.rule w J (price c b)) (price c b) ⟨l,hl⟩ ε}ᶜ)
          ≤ ENNReal.ofReal (α*r)

theorem Lag.guessing (hg : N.Lag) (hd : 0 < Data.margin d)
    (ht : N.Prepares) (hc : N.Precision) : N.Guessing := by
  intro B η hη
  obtain ⟨J,hJ⟩ := Bell.reliable (u 0) C hd hη B
  refine ⟨J,fun w k hk c hcost b => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  refine hg.guide ht (B := B) hη N.shortCount
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4/5) (peak_pos (k+1)).le)
    (fun a _ hr => hc.shorter a hr hk) hcost (b+2*log (1/Entropy.h)-1)
    (N.Strikes B η w (Guess.rule w J (price c b)) (price c b)) ?_
  intro l L
  have ha := Bell.later (N.model 0 l) w
  filter_upwards [(Bell.difference (N.model 0 l) w c b).eventually
    (Ioi_mem_nhds (sub_one_lt _)),
    ha.eventually (eventually_ge_atTop J),ha.eventually (Bell.price_le c b)]
    with ε hh hi hu he hs hv hl hq
  refine ⟨he,hs,Guess.rings hv hl hq hJ hi ?_⟩
  change budget c (b+2*log (1/Entropy.h)-1) ε ≤
    Bell.scale (roundAt u l (N.changes l) w ε) (price c b (roundAt u l (N.changes l) w ε))
  rw [Bell.scale,min_eq_left hu]
  simp only [budget] at hh ⊢
  linarith only [hh]

theorem Aligned.guess (h : N.Aligned v) (hu : N.Guessing)
    (hR : 1 < R) (hk : 0 < k) (hr : 4/5*peak k ≤ α) (hc : 2*((w:ℝ)+k) < c) :
    c ∈ N.independent R w α := by
  obtain ⟨J,hJ⟩ := hu 0 1 one_pos
  exact h.use_current hR hr (hJ w k hk c hc 0)

end
end Tidal.Letter.Assembly
