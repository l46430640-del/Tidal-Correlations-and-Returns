import Tidal.Solo.Rule
import Tidal.Solo.Examples
import Tidal.Pattern.Spelling

open Set Filter Topology Real
namespace Tidal.Solo
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Scale

variable {A C σ l δ : ℝ} {E H : Set ℝ} {f : ℝ → ℝ}
  {U : ℝ → ℕ → Bool} {R : ℝ → ℕ → ℕ} {k n : ℕ}

def Hard (H : Set ℝ) (δ : ℝ) (U : ℝ → ℕ → Bool) (R : ℝ → ℕ → ℕ) (k n : ℕ) :=
  ∃ a ∈ H, ∃ b ∈ H, ∃ ε ∈ H, 0 < a ∧ a < b ∧ 0 < ε ∧ b+ε < δ ∧
    a+ε ∈ H ∧ b+ε ∈ H ∧ Alternative U R a b ε k n ∧
    (bell (R a) ε = n+3 ∧ bell (R b) ε = n+3) ∧
    ∀ test, Uses k test →
      ¬ (Timely 2 test ε (U a) (R a) (R (a+ε)) ∧ Timely 2 test ε (U b) (R b) (R (b+ε)))

theorem hard {p : Letter.Logbook A C (f l)} (h : Supply A σ l E H f) (ht : Scale.error A ≤ 1/32)
    (hp : Letter.Marginal p) (hδ : 0 < δ) (k : ℕ)
    (hu : ∀ t ∈ H, U t = bits (f (l+t))) (hr : ∀ t ∈ H, R t = digit (f (l+t))) :
    Letter.Span.frequencyAtLeast (Hard H δ U R k) (share [1] (by simp [Echo.Legal])) := by
  refine Pattern.weaken (examples h hp hδ k) ?_
  rintro n ⟨a,ha,b,hb,ε,hε,hl,hb',he,hq,h₁,h₂,h₃⟩
  have hm : Alternative U R a b ε k n := by
    constructor
    · rw [hu _ ha,hu _ hb,hr _ ha,hr _ hb]
      exact h₃.same
    · rw [hr _ ha,hr _ h₁]; exact h₃.later
    rw [hr _ hb,hr _ h₂]; exact h₃.earlier
  have hv (t : ℝ) (h₀ : t ∈ H) (h₁ : t+ε ∈ H) : Local (R t) (R (t+ε)) ε := by
    rw [hr t h₀,hr _ h₁]
    have hh := h.chart.localize ht (h.allowed t h₀) (h.allowed _ h₁) (by linarith)
    rwa [add_sub_add_left_eq_sub,add_sub_cancel_left,abs_of_pos he] at hh
  exact ⟨a,ha,b,hb,ε,hε,hl,hb',he,hq,h₁,h₂,hm,hm.rings (hv _ ha h₁) (hv _ hb h₂),
    fun _ => hm.failure⟩

end
end Tidal.Solo
