import Tidal.Cluster.Display
import Tidal.Cluster.Lane
import Tidal.Pattern.Write

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

structure Fits (R : ℕ) (Z ε x y : ℝ) (n : ℕ) : Prop where
  history : Rival.History x y n
  sample : ∀ a ≤ n, ∀ P, Watch.Sampled y ε a P →
    Grid.Coincide R Z (gaussMap^[a] x) P (n-a)

variable {x y d T Z ε : ℝ} {R s H n p j : ℕ}

theorem past (hx : Base x) (hy : Base y) (ha : Agree n x y)
    (hl : 3 ≤ digit x n) (hr : 3 ≤ digit y n) :
    Rival.History x y n :=
  Rival.History.of_last hx hy ha ((Pattern.digit_true hx hl).trans
    (Pattern.digit_true hy hr).symm)

theorem Ready.fits (h : Ready d x (grid R s H) T n) (hR : 1 < R) (hz : Z ≤ top s H)
    (he : ε ∈ Ioc (0:ℝ) (mesh x n))
    (hc : x ∉ risk (grid R s H) (64*radius x n T) n n)
    (hx : Base x) (hy : Base y) (ha : Agree n x y) (hd : |x-y| ≤ 8*radius x n T)
    (hl : 3 ≤ digit x n) (hr : 3 ≤ digit y n) :
    Fits R Z ε x y n :=
  ⟨past hx hy ha hl hr,fun _ hi _ hp => h.display hR hz hc hi
    (h.sample he hx.typical.1 hy.typical.1 ha hd hi hp)⟩

/-- The split in lengths occurs at n, then both arms spell v.
The first zero on the left after v selects the exact bit date. -/
theorem dates {a w q : ℕ} {v : ℕ → Bool}
    (hx : Base x) (hy : Base y) (ha : Agree (a+w) x y)
    (hb : Block (stencil w v) x a (a+w+(s+1)))
    (hd : Delay x (a+w+(s+1)) j) (hm : Match v s q (a+w) y) (hj : j ≤ q) :
    Echo.splitAt x y = a+w ∧ gap x y = a+w+(s+1)+j := by
  have h₁ := hb.split (by omega)
  have hn := hm.start
  have hh := past hx hy ha (by omega) hn.ge
  refine ⟨Scale.split_eq hx.typical.1 hy.typical.1 ha (by omega),
    first_eq (P := differs x y) ⟨?_,?_⟩⟩
  · change Letter.bits x (a+w+(s+1)+j) ≠ Letter.bits y (a+w+(s+1)+j)
    rw [hm.endRun _ hj,Echo.rule hx,hd.2]
    simp [Echo.letter]
  intro i hi
  apply not_not.mpr
  by_cases h : i ≤ a+w
  · exact hh.2 i h
  rcases lt_or_ge i (a+w+(s+1)) with he|he
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a+w+1 ≤ i by omega)
    exact (hb.letter hx he).trans (hm.word i (by omega)).symm
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le he
  exact (Pattern.digit_true hx (hd.1 _ ⟨Nat.le_add_right ..,hi⟩)).trans
    (hm.endRun i (by omega)).symm

end
end Tidal.Cluster
