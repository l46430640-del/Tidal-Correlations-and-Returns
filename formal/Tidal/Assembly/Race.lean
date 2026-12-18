import Tidal.Assembly.Length
import Tidal.Assembly.Solve
import Tidal.Deadline.Test

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Online
noncomputable section
open BianchiIX Entropy Crossover
open Alert (Value)
open Deadline (Clear preview)
open Echo (splitAt)
open scoped Classical

variable {A C d B η ε x y M : ℝ} {R w : ℕ}
  {X Y : ℝ → ℂ} {i k : ℕ → Scan.Cut} {round : Bool}

/-- Report the first unequal length at the first calibrated reading
whose w-step digits differ. -/
def count (R w : ℕ) (round : Bool) : Strategy := fun ε a _ F H =>
  if 2*log (m ε) ≤ a ∧ digit (latest R round F) w ≠ digit (latest R round H) w
    then some (0,a+w) else none

def race (R w : ℕ) (round : Bool) {a d : ℕ} (F H : Tape a d) : Ordering :=
  Deadline.order (preview (gaussMap^[w] (latest R round F)))
    (preview (gaussMap^[w] (latest R round H)))

def Decided (R w : ℕ) (round : Bool) (ε M : ℝ) (X Y : ℝ → ℂ) (i k : ℕ → Scan.Cut)
    (q : ℕ × ℕ) :=
  let a := min q.1 q.2-(w+1)
  w+1 ≤ min q.1 q.2 ∧
    race R w round (Tape.signal R a ε M X i) (Tape.signal R a ε M Y k) = compare q.1 q.2 ∧
    Counted (run (count R w round) R ε M X Y i k) w 0 q.2

theorem decide_dates (h : Clear A C d B η x y ε M 0 (w+1) w)
    (hx : ∀ a, Value A C d B η x a (Scan.phase X a))
    (hy : ∀ a, Value A C d B η y a (Scan.phase Y a))
    (hR : 1 < R) (round : Bool) (i k : ℕ → Scan.Cut) :
    Decided R w round ε M X Y i k (gap x y,splitAt x y) := by
  have ha := h.start (n := Budget.joint x y) le_rfl
  have hg := h.order (Nat.sub_add_cancel h.space)
    (reading ha hR (hx _) round i) (reading ha hR (hy _) round k)
  have hn : w+1 ≤ splitAt x y := h.space.trans (min_le_right ..)
  have hb := h.start (n := splitAt x y) (min_le_right ..)
  have hc : 2*log (m ε) ≤ (↑(splitAt x y-w):ℝ) :=
    hb.trans (Nat.cast_le.mpr (by omega))
  have test (a : ℕ) (ht : 2*log (m ε) ≤ a) (hd : a+w ≤ splitAt x y) :=
    h.digits ht hd (reading ht hR (hx a) round i) (reading ht hR (hy a) round k)
  have he : splitAt x y-w+w = splitAt x y := by omega
  refine ⟨h.space,hg,splitAt x y-w,he.le,(0,splitAt x y-w+w),?_,by simpa only [add_zero] using he.ge,by simpa only [add_zero] using he.le,?_⟩
  · exact if_pos ⟨hc,(test _ hc he.le).mpr he⟩
  intro a ht
  exact if_neg fun hs => (show a+w ≠ splitAt x y by omega)
    ((test a hs.1 (by omega)).mp hs.2)

end
end Tidal.Letter.Online
