import Tidal.Alert.Report
import Tidal.Assembly.Online
import Tidal.Assembly.Marginal

open Set Filter Topology Real
namespace Tidal.Letter.Online
noncomputable section
open Crossover
open Alert (Rounded report)
open scoped Classical

variable {A C d B η ε Z x y K : ℝ} {R a w : ℕ} {X Y : ℝ → ℂ} {i k : ℕ → Scan.Cut}

/-- Use only the last pair of truncated readings, or only the last
pair of nearest readings. No date or clock is supplied. -/
def latest (R : ℕ) (round : Bool) {n d : ℕ} (F : Tape n d) : ℝ :=
  let z := F.numbers (Fin.last n) (Fin.last d)
  (↑(if round then z.2 else z.1) : ℝ)/R^d

def predict (R : ℕ) (round : Bool) (price : ℝ → ℝ) : Strategy :=
  fun ε a _ F G => if 2*log (m ε) ≤ a then
    report a (price ε) (latest R round F) (latest R round G)
  else none

theorem reading (ha : 2*log (m ε) ≤ a) (hR : 1 < R)
    (hv : Alert.Value A C d B η x a (Scan.phase X a)) (round : Bool) (i : ℕ → Scan.Cut) :
    Rounded A C d B η x Z a (latest R round (Tape.signal R a ε Z X i)) := by
  have he : latest R round (Tape.signal R a ε Z X i) =
      Grid.read R Z round (Scan.phase X a) := by
    simp only [latest,Tape.signal,Tape.codes,Fin.val_last,if_pos ha,Grid.read]
  rw [he]
  exact Grid.rounded hR hv le_rfl round

/-- A positive test at any calibrated round before the first split
can have only one answer. -/
theorem sound (h : Alert.Window A C d B η x y ε K a)
    (hm : Z ≤ 2*m ε) (ha : a ≤ Budget.joint x y)
    {r s : ℝ} (hr : Rounded A C d B η x Z a r) (hs : Rounded A C d B η y Z a s)
    (ht : report a Z r s ≠ none) :
    report a Z r s = some (gap x y,Echo.splitAt x y) := by
  have hf : Alert.confirmed Z r s := by_contra fun he => ht (if_neg he)
  exact Alert.answer hf (h.rounded hm (by simp) hr) (h.rounded hm (by simp) hs)
    (Alert.matching h.bits h.digits ha)

end
end Tidal.Letter.Online
