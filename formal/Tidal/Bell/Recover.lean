import Tidal.Bell.Memory

open Set Filter Topology Real MeasureTheory
namespace Tidal.Bell
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Letter

variable {R J n : ℕ} {p : ℕ → ℝ} {A C d x y ε Z : ℝ} {X : ℝ → ℂ} {i : ℕ → Scan.Cut}

structure Archive (R : ℕ) (p : ℕ → ℝ) (n : ℕ) where
  bits : Fin (n+1) → Bool
  lengths : Fin n → ℕ
  numbers : Film R p (n+1)

def archive (R : ℕ) (p : ℕ → ℝ) (n : ℕ) (X : ℝ → ℂ) (i : ℕ → Scan.Cut) :
    Archive R p n :=
  ⟨fun a => Scan.word X i a,fun a => Scan.lengths X i a,film R p (n+1) X⟩

def Fits (A C d ε Z : ℝ) (F : Tape n (Grid.places R Z)) (s : Starts R p J) (X : ℝ → ℂ) :=
  ∃ x i, ∃ h : Tracked A C d x X i, Point x ∧ Tape.signal R n ε Z X i = F ∧ h.start R p J = s

def recover (A C d ε Z : ℝ) (F : Tape n (Grid.places R Z)) (s : Starts R p J) :
    Archive R p n :=
  ⟨F.bits,F.lengths,if h : ∃ X, Fits A C d ε Z F s X then film R p (n+1) h.choose else 0⟩

theorem Locked.recover (hx : Locked R p A C d x J) (hR : 1 < R) (he : Available p n ε Z)
    (hp : Point x) (hq : Point y) (ha : Agree n x y) (h : Tracked A C d y X i) :
    Bell.recover A C d ε Z (Tape.signal R n ε Z X i) (h.start R p J) = archive R p n X i := by
  have ht : ∃ Y, Fits A C d ε Z (Tape.signal R n ε Z X i) (h.start R p J) Y :=
    ⟨X,y,i,h,hq,rfl,rfl⟩
  obtain ⟨z,j,hg,hz,hf,hs⟩ := ht.choose_spec
  unfold Bell.recover archive
  rw [dif_pos ht,← hx.film he hR hp hq hz ha h hg hf.symm hs.symm]
  rfl

end
end Tidal.Bell
