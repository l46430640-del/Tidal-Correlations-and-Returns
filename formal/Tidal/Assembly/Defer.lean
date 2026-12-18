import Tidal.Assembly.Online

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open scoped Classical

variable {n a w e : ℕ} {q : ℕ × ℕ}

/-- Announce the first answer in a prefix, if there has been one. -/
def played (n : ℕ) (f : ℕ → Option (ℕ × ℕ)) :=
  if ∀ a ≤ n, f a = none then none else some (Online.heard n f)

theorem played_eq {g f : ℕ → Option (ℕ × ℕ)}
    (he : ∀ i ≤ n, g i = f i) (ha : f a = some q) (hb : ∀ i < a, f i = none)
    (hk : a ≤ min q.1 q.2) :
    played n g = if a ≤ n then some q else none := by
  unfold played
  by_cases h : a ≤ n
  · have ht : Online.Timely f (min q.1 q.2-a) q := ⟨a,by omega,ha,hb⟩
    have hn : ¬∀ i ≤ n, g i = none := fun hx =>
      Option.some_ne_none _ (ha.symm.trans ((he a h).symm.trans (hx a h)))
    rw [if_neg hn,if_pos h,ht.heard (by omega) he]
  rw [if_neg h,if_pos (fun i hi => (he i hi).trans (hb i (by omega)))]

/-- The first answer can be replayed as soon as the first complete
prefix is available. The original rule may have spoken much earlier. -/
theorem defer {f g : ℕ → Option (ℕ × ℕ)} {F : ℕ → ℕ → Option (ℕ × ℕ)}
    (ht : Online.Timely f w q) (hl : e ≤ min q.1 q.2-w)
    (ha : ∀ n < e, g n = none)
    (hb : ∀ n, e ≤ n → n ≤ min q.1 q.2-w → g n = played n (F n) ∧
      ∀ i ≤ n, F n i = f i) :
    Online.Timely g w q := by
  obtain ⟨a,h₁,h₂,h₃⟩ := ht
  have hv (n) (he : e ≤ n) (hn : n ≤ min q.1 q.2-w) :
      g n = if a ≤ n then some q else none := by
    obtain ⟨hv,hu⟩ := hb n he hn
    exact hv.trans (played_eq hu h₂ h₃ (by omega))
  refine ⟨max e a,by omega,?_,?_⟩
  · rw [hv _ (le_max_left ..) (by omega),if_pos (le_max_right ..)]
  intro n hn
  rcases lt_or_ge n e with h|h
  · exact ha n h
  rw [hv n h (by omega),if_neg (by omega)]

end
end Tidal.Letter.Assembly
