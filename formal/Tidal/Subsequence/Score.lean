import Tidal.Subsequence.Reward

open Set Filter Topology Real
namespace Tidal.Subsequence
noncomputable section
open BianchiIX MeasureTheory Mixing Fluctuation
open Deviation (Pair bit mbit invariant median)
open scoped ENNReal Classical

/-! The score is normalized to stay in [0,1]. In unscaled units a
match earns a factor 54, and at a mismatch we sum both continuations. -/

def score : ℕ → ℕ → Pair → ℝ
  | 0, m => fun _ => (1/54)^m
  | n+1, 0 => fun _ => (1/54)^(n+1)
  | n+1, m+1 => fun p => (takeTwo (score n m) p + dropLeft (score n (m+1)) p +
      dropRight (score (n+1) m) p)/54
termination_by n m => n+m

theorem valid (n m : ℕ) : Reward (score n m) := by
  induction n generalizing m with
  | zero =>
    rw [score]
    exact ⟨measurable_const,fun _ => ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩,fun _ _ => rfl⟩
  | succ n ih =>
    induction m with
    | zero =>
      rw [score]
      exact ⟨measurable_const,fun _ => ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩,fun _ _ => rfl⟩
    | succ m im =>
      rw [score]
      have a := (ih m).take
      have b := (ih (m+1)).left
      have c := im.right
      refine ⟨((a.meas.add b.meas).add c.meas).div_const _,fun p => ?_,?_⟩
      case refine_2 =>
        intro x y u v e f
        rw [a.stable e f,b.stable e f,c.stable e f]
      obtain ⟨ha,ha'⟩ := a.unit p
      obtain ⟨hb,hb'⟩ := b.unit p
      obtain ⟨hc,hc'⟩ := c.unit p
      constructor <;> linarith

theorem same_step (n m : ℕ) :
    sameMass (score (n+1) (m+1)) = (∫ p, takeTwo (score n m) p ∂invariant)/54 := by
  rw [sameMass,← integral_div]
  apply integral_congr_ae
  refine .of_forall fun p => ?_
  rw [splitAt,score]
  by_cases h : bit p.1 = bit p.2 <;> simp [takeTwo,dropLeft,dropRight,h,Ne.symm]

theorem diff_step (n m : ℕ) :
    diffMass (score (n+1) (m+1)) =
      ((∫ p, dropLeft (score n (m+1)) p ∂invariant) +
        ∫ p, dropRight (score (n+1) m) p ∂invariant)/54 := by
  rw [diffMass,← integral_add (valid _ _).left.integrable (valid _ _).right.integrable,
    ← integral_div]
  apply integral_congr_ae
  refine .of_forall fun p => ?_
  rw [splitAt,score]
  by_cases h : bit p.1 = bit p.2 <;> simp [takeTwo,dropLeft,dropRight,h,Ne.symm]

theorem total_mass {F : Pair → ℝ} (h : Reward F) :
    (∫ p, F p ∂invariant) = sameMass F+diffMass F := by
  simpa [splitAt] using h.integrate 1 1

theorem axis (n : ℕ) :
    sameMass (fun _ => (1/54)^n) ≤ 4*(1/9:ℝ)^n ∧
    diffMass (fun _ => (1/54)^n) ≤ (1/9:ℝ)^n := by
  have hh (s d : ℝ) (hs : s ∈ I) (hd : d ∈ I) :
      (∫ p, splitAt s d (fun _ => (1/54)^n) p ∂invariant) ≤ (1/9:ℝ)^n := by
    have h : Reward (fun _ => (1/54)^n) :=
      ⟨measurable_const,fun _ => ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩,
        fun _ _ => rfl⟩
    have ha := (h.split hs hd).integrable
    have he : ∀ p : Pair, splitAt s d (fun _ => (1/54)^n) p ≤ (1/9:ℝ)^n := by
      intro p
      refine (mul_le_of_le_one_left (by positivity : 0 ≤ (1/54:ℝ)^n)
        (show (if bit p.1 = bit p.2 then s else d) ≤ 1 by split; exact hs.2; exact hd.2)).trans ?_
      gcongr
      norm_num
    simpa using integral_mono ha (integrable_const _) he
  exact ⟨(hh _ _ (by simp [I]) (by simp [I])).trans (le_mul_of_one_le_left (by positivity)
    (by norm_num)),hh _ _ (by simp [I]) (by simp [I])⟩

theorem budget (n m : ℕ) :
    sameMass (score n m) ≤ 4*(1/9:ℝ)^(n+m) ∧
    diffMass (score n m) ≤ (1/9:ℝ)^(n+m) := by
  induction n generalizing m with
  | zero => rw [score,zero_add]; exact axis m
  | succ n ih =>
    induction m with
    | zero => rw [score,add_zero]; exact axis (n+1)
    | succ m im =>
      rw [same_step,diff_step]
      obtain ⟨h₁,h₂⟩ := ih m
      obtain ⟨h₃,h₄⟩ := ih (m+1)
      obtain ⟨h₅,h₆⟩ := im
      have ha := (valid n m).hit
      have hb := (valid n (m+1)).miss
      have hc := (valid (n+1) m).miss'
      simp only [pow_add,pow_one] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
      constructor
      · linarith only [ha,h₁,h₂,show 0 ≤ (1/9:ℝ)^n*(1/9)^m by positivity]
      linarith only [hb,hc,h₃,h₄,h₅,h₆]

end
end Tidal.Subsequence
