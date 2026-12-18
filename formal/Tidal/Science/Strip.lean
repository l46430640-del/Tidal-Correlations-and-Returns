import Tidal.Science.Ranks
import Tidal.Location.Rational
import Tidal.Near.Bands

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! The whole descending row of incoming parameters in each era.
The member in the selected interval, if present, is penultimate. -/

namespace Logbook
variable {A C x : ℝ} (b : Logbook A C x) {i k : ℕ}

theorem row (hi : i ∈ Ioc (b.j k) (b.j (k+1))) :
    Shadow.q b.a.r i = (↑(b.j (k+1)-i):ℝ)+1+sequence x (k+1) := by
  have hr := b.chain.late.regular.run i (b.j (k+1)-i)
    (fun j hj => b.chain.inside k _ (hi.1.trans_le (Nat.le_add_right ..)) (by omega))
  rw [Nat.add_sub_of_le hi.2,b.chain.rank,← add_assoc] at hr
  exact hr

theorem contains (k : ℕ) :
    b.marked k ↔ 2 ≤ b.j (k+1)-b.j k ∧ 1/2 < sequence x (k+1) := by
  have hs := strong b b.chain.point k
  have hd : b.j (k+1)-b.j k = digit x k := b.chain.lengths _
  have ht : sequence x (k+1) < 1 := (b.chain.point.iter _).1.2
  rw [← hs,hd,selected_digit b.chain.point]
  simp only [Ranks.strong,Fin.val_zero,Fin.val_one,Nat.add_zero,Set.mem_Ioo,ht,and_true]

theorem selected (hi : i ∈ Ioc (b.j k) (b.j (k+1))) :
    Shadow.q b.a.r i ∈ Ioo (5/2:ℝ) 3 ↔ b.marked k ∧ i+1 = b.j (k+1) := by
  have h0 : 0 < sequence x (k+1) := (b.chain.point.iter _).1.1
  have ht : sequence x (k+1) < 1 := (b.chain.point.iter _).1.2
  rw [b.row hi,b.contains,Set.mem_Ioo]
  constructor
  · rintro ⟨hl,hr⟩
    have ha : 0 < b.j (k+1)-i := by exact_mod_cast (by linarith : (0:ℝ) < ↑(b.j (k+1)-i))
    have hb : b.j (k+1)-i < 2 := by exact_mod_cast (by linarith : (↑(b.j (k+1)-i):ℝ) < 2)
    have h := hi.1
    rw [show b.j (k+1)-i = 1 by omega,Nat.cast_one] at hl
    exact ⟨⟨by omega,by linarith⟩,by omega⟩
  rintro ⟨⟨_,hh⟩,he⟩
  rw [show b.j (k+1)-i = 1 by omega,Nat.cast_one]
  constructor <;> linarith

end Logbook

end
end Tidal.Letter
