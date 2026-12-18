import Tidal.Science.Threshold
import Tidal.Boundary.Tail
import Tidal.Boundary.Rise

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

open Timing Boundary
variable {x y A C τ g δ : ℝ} {Y : ℝ → ℝ} {D : Set ℝ}

/-- Number of mismatches among the first n recorded pairs. -/
def mistakes (b : Logbook A C x) (c : Logbook A C y) (n : ℕ) :=
  ∑ k ∈ Finset.range n, if b.word k ≠ c.word k then (1:ℝ) else 0

theorem mistakes_eq (b : Logbook A C x) (c : Logbook A C y) :
    mistakes b c = Crossover.count x y := by
  unfold mistakes
  rw [b.word_eq,c.word_eq]
  rfl

/-- Locate a cutoff relative to any late event using the measured
era lengths. The slope and error bounds are common to the whole
regular phase set and all large cutoffs. -/
theorem Logbook.inverse {S : Set ℝ} (hr : Watch.Regular S)
    (A C : ℝ) (hg : 0 < g) (hτ : 0 < τ) (r : Instrument) :
    ∃ B > 0, ∃ M > 0, ∃ L₀ : ℝ, ∀ᶠ i in atTop,
      ∀ z ∈ S, Point z → ∀ b : Logbook A C z, (r = .proper → b.start.G ≤ g) →
      ∀ L ≥ L₀, ∃ u ∈ Icc (log 2/2) M, |sL L-2*log (b.continuants i).1 -
        u*((b.visible τ L r:ℝ)-i)| ≤ B*log (size i) := by
  obtain ⟨M,hM,hc⟩ := hr.increment
  let K := error A C (bound C g r) M τ
  have hK : 0 < K := error_pos (bound_pos hg C r) A C M τ
  obtain ⟨L₀,hL⟩ := eventually_atTop.1
    (levels.and (scale_top.eventually (eventually_gt_atTop ((M+K)*size 0))))
  have hp := log_pos one_lt_two
  refine ⟨K+3*M+2,by positivity,M+log 2/2,by positivity,L₀,?_⟩
  filter_upwards [size_top.eventually (eventually_ge_atTop (K/(log 2/2)))]
    with i hi z hz h b hb L hl
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hL L hl
  obtain ⟨hf,ho⟩ := b.ready hτ r hg hr hz hM (hc _ hz) hb h₁ h₂ h₃
  rw [← ho,b.Q_eq h]
  exact slope hf hK.le (hc _ hz) hM ((div_le_iff₀' (half_pos hp)).mp hi)

namespace Law
variable (p : Law x Y D)
include p

theorem layer (A C : ℝ) (hg : 0 < g) (hτ : 0 < τ) (r : Instrument) :
    ∃ B > 0, ∃ M > 0, ∃ L₀ : ℝ, ∀ᶠ ε in 𝓝[D] 0,
      ∀ z ∈ ({x,Y ε} : Set ℝ), ∀ b : Logbook A C z, (r = .proper → b.start.G ≤ g) →
      ∀ L ≥ L₀, Band B M (m ε) (sL L) (gap x (Y ε)) (b.visible τ L r) := by
  obtain ⟨S,hr,hx,hy⟩ := p.control
  obtain ⟨H,hH,hh⟩ := p.first_time
  obtain ⟨B,hB,M,hM,L₀,he⟩ := Logbook.inverse hr A C hg hτ r
  refine ⟨H+2*B,by positivity,M,hM,L₀,?_⟩
  filter_upwards [hh,(gap_top p.toTrack).eventually he,p.size_first,self_mem_nhdsWithin]
    with ε hu hv hs hε z hz b hb L hl
  have hz' : z ∈ S ∧ Point z := by
    rcases mem_insert_iff.mp hz with rfl|hy'
    · exact ⟨hx,p.base.typical.1⟩
    rw [mem_singleton_iff.mp hy']
    exact ⟨hy ε hε,(p.perturbed ε hε).continuous.valid.2⟩
  obtain ⟨u,ht,hv'⟩ := hv z hz'.1 hz'.2 b hb L hl
  rw [b.Q_eq hz'.2] at hv'
  exact band hB.le ht hv' hs (hu _ hz)

end Law

end
end Tidal.Letter
