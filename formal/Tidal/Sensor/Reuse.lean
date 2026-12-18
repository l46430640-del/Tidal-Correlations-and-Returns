import Tidal.Sensor.Tape

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical Matrix

namespace Sensor.Tape
variable {A C x η B : ℝ} {b : Logbook A C x} {g : Weaver.Metric} {m : ℕ}
  {L s : ℕ → ℕ} {M : ℕ → Mat}

def previous (s : ℕ → ℕ) (i : ℕ) :=
  Nat.findGreatest (fun k => s k ≤ i) i

/-- The same report is used until the next sample arrives. -/
def reuse (s : ℕ → ℕ) (M : ℕ → Mat) : Tape :=
  ⟨fun i => s 0+i-s (previous s (s 0+i)),fun i => M (previous s (s 0+i))⟩

theorem reuse_samples (hs : StrictMono s) (h₀ : s 0 = m)
    (hl : ∀ j, s (j+1) ≤ s j+L (s j)+1) (he : ∀ j, Weighted η B b g (s j) (M j)) :
    (reuse s M).Samples η B b g m L := by
  subst m
  intro i
  let k := previous s (s 0+i)
  have hh : s k ≤ s 0+i := Nat.findGreatest_spec (P := fun j => s j ≤ s 0+i)
    (Nat.zero_le _) (Nat.le_add_right ..)
  have ha : s 0+i < s (k+1) := by
    by_contra! h
    have hk : k+1 ≤ k := Nat.le_findGreatest (P := fun j => s j ≤ s 0+i)
      ((hs.id_le (k+1)).trans h) h
    omega
  refine ⟨s k,hs.monotone (Nat.zero_le _),Nat.add_sub_of_le hh,?_,he k⟩
  change s 0+i-s k ≤ L (s k)
  have := hl k
  omega

def schedule (m : ℕ) (L : ℕ → ℕ) : ℕ → ℕ
  | 0 => m
  | i+1 => schedule m L i + L (schedule m L i) + 1

theorem scheduled (h : ∀ i, Weighted η B b g (schedule m L i) (M i)) :
    (reuse (schedule m L) M).Samples η B b g m L :=
  reuse_samples (strictMono_nat_of_lt_succ fun i => by
    rw [schedule]; exact Nat.lt_succ_of_le (Nat.le_add_right ..)) rfl
    (fun _ => le_rfl) h

theorem possible (η B : ℝ) (b : Logbook A C x) (g : Weaver.Metric) (m : ℕ) (L : ℕ → ℕ) :
    ∃ M, (reuse (schedule m L) M).Samples η B b g m L := by
  let f := Axes.standard b
  exact ⟨fun i => f.weyl g (b.lead (schedule m L i)),scheduled fun i =>
    Weighted.exact _ _ _ f (b.stamp_in .early _)⟩

end Sensor.Tape

end
end Tidal.Letter
