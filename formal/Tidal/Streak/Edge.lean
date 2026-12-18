import Tidal.Streak.Envelope
import Tidal.Resolution.Edge

open Set Filter Topology Real
namespace Tidal.Streak
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)

variable {E : Set ℝ} {f : ℝ → ℝ}

def edge (p : ℝ) (i : ℕ) :=
  log (Resolution.count i) + p*log (log (Resolution.count i))

theorem edge_eq (p : ℝ) (i : ℕ) : -log (Resolution.gauge (2*p) i) = edge p i := by
  have h₁ := one_pos.trans (Resolution.count_gt i)
  have h₂ := one_pos.trans (Resolution.log_count i)
  rw [Resolution.gauge,log_inv,neg_neg,log_mul h₁.ne' (by positivity),log_rpow h₂,edge]
  ring

theorem Cap.mono {q : ℕ → ℝ} {ε s t : ℝ} {i j : ℕ}
    (h : Cap q ε i j s) (hst : s ≤ t) : Cap q ε i j t :=
  ⟨h.1.trans_le hst,h.2.1.trans_le hst,h.2.2.trans_le hst⟩

/-- The three simultaneous upper envelopes are in units of log time.
Index zero denotes the first mark. -/
structure Sharp (E : Set ℝ) (f : ℝ → ℝ) (l : ℝ) : Prop where
  upper : ∀ p > (1:ℝ), ∀ b : ℝ, ∀ᶠ i in atTop, ∀ ε > 0, l+ε ∈ E →
    bits (f l) i ≠ bits (f (l+ε)) i →
    Cap (Q (f l)) ε i (splitAt (f l) (f (l+ε))) (edge p i+b)
  lower : ∀ D, RightFull D → ∀ b : ℝ, ∀ δ > 0, ∃ᶠ i in atTop, ∃ ε ∈ D, ε ∈ Ioo 0 δ ∧
    l+ε ∈ E ∧ Burst (Q (f l)) (bits (f l)) (bits (f (l+ε)))
      (digit (f l)) (digit (f (l+ε))) ε i (edge 1 i+b)

theorem sharp (h : Echo.Uniform E f) (he : MeasurableSet E) (hf : Measurable f) :
    ∀ᵐ l ∂volume.restrict E, Sharp E f l := by
  have hu : ∀ᵐ l ∂volume.restrict E, ∀ p : ℚ, (1:ℝ) < p →
      Bounded E f (Resolution.gauge (2*p)) l := by
    apply ae_all_iff.mpr
    intro p
    by_cases hp : (1:ℝ) < p
    · have ht : 0 < 2*(p:ℝ) := by linarith
      filter_upwards [bounded_on h he hf (Resolution.gauge_scale ht)
        ((Resolution.gauge_sum ht).mpr (by linarith))] with x hx _
      exact hx
    exact .of_forall fun _ hh => (hp hh).elim
  have hd : ¬Summable (Resolution.gauge (2*1)) := by
    rw [Resolution.gauge_sum (by norm_num)]
    norm_num
  filter_upwards [hu,bursts h he hf (Resolution.gauge_scale (by norm_num)) hd] with l hl hb
  constructor
  · intro p hp b
    obtain ⟨z,hz,hp'⟩ := exists_rat_btwn hp
    filter_upwards [hl z hz b] with i hi ε hε hy h₁
    apply (hi ε hε hy h₁).mono
    rw [edge_eq]
    exact add_le_add_left (add_le_add_right
      (mul_le_mul_of_nonneg_right hp'.le (log_pos (Resolution.log_count _)).le) _) _
  intro D hD b δ hδ
  simpa only [edge_eq] using hb D hD b δ hδ

end
end Tidal.Streak
