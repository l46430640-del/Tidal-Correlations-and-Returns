import Tidal.Scale.Sharp
import Tidal.Pattern.Spelling

open Set Filter Topology Real
namespace Tidal.Scale
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)

open Letter.Span (frequencyAtLeast)

variable {δ M : ℝ} {H : Set ℝ}
  {u : ℕ → Bool} {r : ℕ → ℕ} {V : ℝ → ℕ → Bool} {T : ℝ → ℕ → ℕ}

def mask (s : ℕ → ℕ) (n : ℕ) := fun i => if i = n+2 then 0 else s i

/-- Give the observer n, both full bit records, the entire unperturbed
length list and all but one perturbed count. No uniform factor works. -/
def Failure (H : Set ℝ) (u : ℕ → Bool) (r : ℕ → ℕ)
    (V : ℝ → ℕ → Bool) (T : ℝ → ℕ → ℕ) (δ M : ℝ) (n : ℕ) :=
  ∀ estimate : (ℕ → Bool) → (ℕ → ℕ) → ℝ, ∃ ε ∈ H, ε ∈ Ioo 0 δ ∧
    First (fun i => r i ≠ T ε i) n ∧ First (fun i => u i ≠ V ε i) (n+1) ∧
    estimate (V ε) (mask (T ε) n) ∉ Icc (ε/M) (M*ε)

theorem ambiguous_failure {n : ℕ} (h : Ambiguous H u r V T δ (M^2) n) (hM : 0 < M) :
    Failure H u r V T δ M n := by
  obtain ⟨ε,hε,hp,η,hη,hq,hg,hb⟩ := h
  have he : mask (T ε) n = mask (T η) n := by
    funext i
    unfold mask
    split
    · rfl
    exact (hb.single i).mpr ‹_›
  intro estimate
  by_cases ha : estimate (V ε) (mask (T ε) n) ∈ Icc (ε/M) (M*ε)
  · refine ⟨η,hη,hq,hb.after,by rw [← hb.words]; exact hb.bit,fun hh => ?_⟩
    rw [hb.words,he] at ha
    have ht := (div_le_iff₀ hM).mp (hh.1.trans ha.2)
    exact hg.not_ge (ht.trans_eq (by ring))
  exact ⟨ε,hε,hp,hb.before,hb.bit,ha⟩

theorem Sharp.failure (h : Sharp H u r V T δ) (hM : 0 < M) :
    ∃ c > 0, frequencyAtLeast (Failure H u r V T δ M) c := by
  obtain ⟨b,hb⟩ := exists_nat_gt (max 3 (3200*M^2))
  obtain ⟨hl,hr⟩ := max_lt_iff.mp hb
  have ht : 3 < b := by exact_mod_cast hl
  exact ⟨_,share_pos _ _,Pattern.weaken (h.inverse (M^2) (by positivity) b ht hr)
    fun _ he => ambiguous_failure he hM⟩

end
end Tidal.Scale
