import Tidal.Pattern.Target

open Set Filter Topology Real
namespace Tidal.Pattern
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits Logbook Marginal)
open Echo (splitAt)
open Watch (time)
open Streak (Sign side)

variable {x y σ : ℝ} {a n k : ℕ}

/-- Only the previous length and the current one are needed. -/
def Slot (σ : ℝ) (a : ℕ) (r : ℕ → ℕ) (n : ℕ) :=
  side σ n = 1 ∧ (∃ j, n = j+1 ∧ r j = a+1) ∧ r n = a+1

theorem runs {i : ℕ} (hs : Sign σ) (h : run x a (k+3) i) :
    ∃ n ∈ Icc (i+1) (i+2), Slot σ a (digit x) n ∧ run x a k n := by
  obtain ⟨n,hn,he⟩ := choose_parity hs i
  obtain ⟨hl,hu⟩ := hn
  have hh (j : ℕ) (hj : i ≤ j) (hm : j ≤ n+k) : digit x j = a+1 := by
    rw [← Nat.add_sub_of_le hj]
    exact h (j-i) (by omega)
  exact ⟨n,⟨hl,hu⟩,⟨he,⟨n-1,by omega,hh _ (by omega) (by omega)⟩,hh _ (by omega) (by omega)⟩,
    fun j hj => hh _ (by omega) (by omega)⟩

/-- The earlier bits and lengths all match. The first different length
begins the specified finite string. -/
structure AtSplit (u v : ℕ → Bool) (r s : ℕ → ℕ) (n : ℕ) (w : Fin k → Fin a) : Prop where
  before : ∀ i < n, u i = v i
  first : First (fun i => r i ≠ s i) n
  block : ∀ j : Fin k, s (n+j) = (w j).val+1

theorem digit_true (hx : Base x) (hn : 3 ≤ digit x n) : bits x n = true := by
  rw [Echo.rule hx n]
  simp [Echo.letter,show digit x n ≠ 1 by omega,show digit x n ≠ 2 by omega]

theorem at_split (hx : Base x) (hy : Base y) (hf : Agree n x y)
    (ha : 3 ≤ a) (hn : Slot σ a (digit x) n) (hk : 0 < k) {w : Fin k → Fin a}
    (hb : ∀ j : Fin k, digit (gaussMap^[n] y) j = (w j).val+1) :
    AtSplit (bits x) (bits y) (digit x) (digit y) n w := by
  have he (i : ℕ) (hi : i < n) := Streak.matching hx.typical.1 hy.typical.1 hf hi
  have hv (j : Fin k) : digit y (n+j) = (w j).val+1 := by
    rw [← hb j,digit,digit,add_comm n,Function.iterate_add_apply]
  refine ⟨?_,⟨?_,fun i hi => not_not.mpr (he i hi)⟩,hv⟩
  · obtain ⟨j,hj,hd⟩ := hn.2.1
    have hh : bits x j = bits y j :=
      (digit_true hx (by omega : 3 ≤ digit x j)).trans
        (digit_true hy (by rw [← he j (by omega)]; omega : 3 ≤ digit y j)).symm
    exact fun i hi => Fan.prior hx hy (fun t ht => hf t (by omega) : Agree j x y) hh i (by omega)
  have hi := hv ⟨0,hk⟩
  simp only [Nat.add_zero] at hi
  have hu := (w ⟨0,hk⟩).isLt
  exact ne_of_gt (by rw [hn.2.2]; omega)

variable {E H : Set ℝ} {f : ℝ → ℝ} {l δ : ℝ}

theorem written (hx : Base (f l)) (hs : Sign σ) (hr : Fan.Access E f l σ)
    (hd : RightFull H) (ht : ∀ ε ∈ H, l+ε ∈ E) (hy : ∀ ε ∈ H, Base (f (l+ε)))
    (ha : 3 ≤ a) (hk : 0 < k) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, Slot σ a (digit (f l)) n → ∀ w : Fin k → Fin a,
      ∃ ε ∈ H, ε ∈ Ioo 0 δ ∧
        AtSplit (bits (f l)) (bits (f (l+ε))) (digit (f l)) (digit (f (l+ε))) n w := by
  suffices ∀ᶠ n in atTop, ∀ w : Fin k → Fin a, Slot σ a (digit (f l)) n →
      ∃ ε ∈ H, ε ∈ Ioo 0 δ ∧
        AtSplit (bits (f l)) (bits (f (l+ε))) (digit (f l)) (digit (f (l+ε))) n w from
    this.mono fun _ h hn w => h w hn
  rw [eventually_all]
  intro w
  obtain ⟨ρ,hρ,htg,hw⟩ := protected_word w
  obtain ⟨R,hR,hv⟩ := hr.aim hd ht (half_pos hρ)
  filter_upwards [(Fan.shrink (f l)).eventually hv,
    (Fan.shrink (f l)).eventually
      ((eventually_lt_nhds (div_pos hδ hR)).filter_mono nhdsWithin_le_nhds)] with n hv hu hn
  have hh := Fan.to_target hx.typical.1 hs (target_point w).1
    (show 0 < side σ n * (target w - gaussMap^[n] (f l)) by
      rw [hn.1,one_mul]; exact sub_pos.mpr (target_side hn.2.2 hk w))
  obtain ⟨ε,hε,he,hc⟩ := hv _ hh
  obtain ⟨hf,hw'⟩ := Fan.branch_near hρ htg (hy _ hε).typical.1 hc
  exact ⟨ε,hε,⟨he.1,he.2.trans ((lt_div_iff₀' hR).mp hu)⟩,
    at_split hx (hy _ hε) hf ha hn hk (hw _ ((hy _ hε).typical.1.iter n) hw')⟩

end
end Tidal.Pattern
