import Tidal.Spelling.Headroom

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Fresh (spell)
open Subsequence (letter)

variable {r : ℝ} {u : ℕ → Bool} {k : ℕ} {S T : Set ℝ}

/-- The same exit estimate will be used with a certified last bit or
with one further bit prescribed. Only the suffix estimate changes. -/
structure Portion (r : ℝ) (u : ℕ → Bool) (k : ℕ) (S : Set ℝ) : Prop where
  letters : S ⊆ target u k
  amount : phase S ≤ ENNReal.ofReal (r*peak k)
  zero : u 0 = false → phase S ≤ ENNReal.ofReal (947/1000*(r*peak k))
  room_for : S.Nonempty → ∀ up : Bool, ∃ t ∈ S,
    phase S ≤ ENNReal.ofReal (1.197*room up (u 0) t*(r*peak k))

theorem reduced (hr : 0 ≤ r) (hk : 0 < k) (hs : S ⊆ target u k)
    (hp : S ⊆ Ioo (0:ℝ) 1) (ht : T ⊆ target u k)
    (hv : phase S ≤ ENNReal.ofReal r * phase T) (hc : Covers (u 0) S T) :
    Portion r u k S := by
  have h {b : ℝ} (ha : phase T ≤ ENNReal.ofReal (b*peak k)) :
      phase S ≤ ENNReal.ofReal (b*(r*peak k)) := by
    refine hv.trans ((mul_le_mul_right ha _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hr]
    congr 1
    ring
  refine ⟨hs,?_,fun he => h ((measure_mono ht).trans (leading_zero hk he).1),?_⟩
  · simpa using h (b := 1) (by simpa using (measure_mono ht).trans (length u k))
  intro hh up
  obtain ⟨t,he,hv⟩ := headroom up hk hh hp hs ht hc
  exact ⟨t,he,h hv⟩

theorem ordinary (hk : 0 < k) (hs : S ⊆ target u k) (hp : S ⊆ Ioo (0:ℝ) 1) :
    Portion 1 u k S :=
  reduced zero_le_one hk hs hp hs (by simp) (Covers.same _ _)

end
end Tidal.Spelling
