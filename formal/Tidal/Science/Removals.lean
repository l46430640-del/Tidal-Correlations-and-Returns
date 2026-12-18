import Tidal.Science.Comparison
import Tidal.Scan.Edits
import Tidal.Crossover.Erasure
import Tidal.Subsequence.Minimum

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! A finite, operational characterization. Arbitrary omissions from
the two records are permitted, preserving their internal order. -/

variable {A C x y : ℝ} {Y : ℝ → ℝ} {D : Set ℝ}
variable (b : Logbook A C x) (c : Logbook A C y)

theorem reconciled_iff (n d : ℕ) :
    Scan.reconciled b.word c.word n d ↔ Subsequence.erased n (x,y) ≤ d := by
  unfold Scan.reconciled
  rw [b.word_eq,c.word_eq]
  constructor
  · rintro ⟨s,hs,t,ht,he,hd,hf⟩
    exact (Subsequence.exact_price (p := (x,y)) hs ht he hf).trans hd
  intro hd
  obtain ⟨s,hs,t,ht,hg,hg',hh⟩ :=
    Subsequence.realize_match (Subsequence.optimal n (x,y))
  refine ⟨s,hs,t,ht,hg.trans hg'.symm,by rw [hg]; exact hd,?_⟩
  rw [hg]
  exact hh

theorem removals_eq (n : ℕ) : Scan.removals b.word c.word n = Subsequence.erased n (x,y) := by
  have h := fun d => (Scan.minimum_deletions b.word c.word n d).symm.trans
    (reconciled_iff b c n d)
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem repair (n : ℕ) {s t : Finset ℕ} (hs : s ⊆ Finset.range n) (ht : t ⊆ Finset.range n)
    (he : s.card = t.card) :
    (Scan.removals b.word c.word n:ℝ) ≤ (n:ℝ)-s.card+Scan.errors b.word c.word n s t := by
  rw [removals_eq,b.word_eq,c.word_eq]
  exact Subsequence.with_errors hs ht he (x,y)

theorem removalRate_eq (n : ℕ) : Scan.removalRate b.word c.word n = Subsequence.share n (x,y) := by
  rw [Scan.removalRate,removals_eq]
  rfl

variable (r : ∀ ε, Logbook A C (Y ε))

open Subsequence (price)

theorem Law.removal_limit (h : Law x Y D) (ε : ℝ) (hε : ε ∈ D) :
    Tendsto (Scan.removalRate b.word (r ε).word) atTop (𝓝 price) := by
  exact (h.perturbed _ hε).joint.erasure.congr fun n => (removalRate_eq b (r ε) n).symm

theorem Law.removal_curve (h : Law x Y D) :
    TendstoUniformlyOn (fun ε n => Scan.removalRate b.word (r ε).word n - price*(2*ramp (horizon ε) n))
      (fun _ => 0) (𝓝[D] 0) (Ioi 0) := by
  simp only [removalRate_eq]
  exact h.toTrack.erasure

theorem Law.removal_after (h : Law x Y D) {δ : ℝ} (hd : 0 < δ) :
    ∃ K > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ n : ℕ,
      |(Scan.removals b.word (r ε).word (first b (r ε)+n):ℝ)-price*n| ≤ δ*n+K*log (m ε) := by
  simp only [removals_eq,first_eq]
  exact h.toTrack.after_first hd

theorem Law.postpone (h : Law x Y D) :
    ∃ K > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ n : ℕ, ∀ s ⊆ Finset.range n,
      ∀ t ⊆ Finset.range n, s.card = t.card →
        (n:ℝ) ≤ first b (r ε) + 10*((n:ℝ)-s.card+Scan.errors b.word (r ε).word n s t) + K*log (m ε) := by
  obtain ⟨K,hK,ht⟩ := h.removal_after b r (sub_pos.mpr Subsequence.one_tenth)
  refine ⟨10*K,by positivity,?_⟩
  filter_upwards [ht,h.base.logs.filter_mono (nhdsWithin_mono _ h.positive)]
    with ε he hu n s hs t ht heq
  have hh := repair b (r ε) n hs ht heq
  let g := first b (r ε)
  have hl := (abs_le.mp (he (n-g))).1
  rcases le_total n g with h'|h'
  · have hb := mul_nonneg hK.le (zero_le_one.trans hu.1)
    linarith only [Nat.cast_le (α := ℝ) |>.mpr h',hh,hb,
      Nat.cast_nonneg (α := ℝ) (Scan.removals b.word (r ε).word n)]
  rw [Nat.add_sub_of_le h',Nat.cast_sub h'] at hl
  linarith only [hl,hh]

end
end Tidal.Letter
