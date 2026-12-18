import Tidal.Deadline.Final
import Tidal.Assembly.Race

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Online
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped Classical

open Alert (Value Rounded)
open Deadline (Clear extraFee)
open Budget (joint)
open Echo (splitAt)
open Spelling (between)

variable {A C d B η ε x y r s M : ℝ} {R a w k L : ℕ}
  {X Y : ℝ → ℂ} {price : ℝ → ℝ}

/-- Silence until a certified pair has exactly the requested lead. -/
def inspect (a w : ℕ) (M r s : ℝ) :=
  match Alert.report a M r s with
  | some p => if a+w = min p.1 p.2 then some p else none
  | none => none

theorem silent (he : a+w < joint x y)
    (hp : |r-gaussMap^[a] x| ≤ 4*exp (-M)) (hq : |s-gaussMap^[a] y| ≤ 4*exp (-M))
    (h : ∀ t < a, Alert.row x t = Alert.row y t) :
    inspect a w M r s = none := by
  unfold inspect
  cases hv : Alert.report a M r s with
  | none => rfl
  | some p =>
    rw [Alert.exact_report hv hp hq h]
    exact if_neg he.ne

def prompt (R w : ℕ) (round : Bool) (price : ℝ → ℝ) : Strategy :=
  fun ε a _ F H => if 2*log (m ε) ≤ a then
    inspect a w (price ε) (latest R round F) (latest R round H)
  else none

theorem waiting (h : Clear A C d B η x y ε M (extraFee L) w (w+k))
    (ha : 2*log (m ε) ≤ a) (he : a+w < joint x y)
    (hr : Rounded A C d B η x M a r) (hs : Rounded A C d B η y M a s) :
    inspect a w M r s = none := by
  have hi := (Nat.le_add_right a w).trans he.le
  obtain ⟨_,v⟩ := h.window _ ha (hi.trans (min_le_right ..))
  exact silent he (v.rounded h.precision (by simp) hr) (v.rounded h.precision (by simp) hs)
    (Alert.matching v.bits v.digits hi)

theorem timely_pair (h : Clear A C d B η x y ε M (extraFee L) w (w+k))
    (he : a+w = joint x y) (hl : gap x y ≤ splitAt x y+L)
    (hk : between x y < k+1)
    (hr : Rounded A C d B η x M a r) (hs : Rounded A C d B η y M a s) :
    inspect a w M r s = some (gap x y,splitAt x y) := by
  unfold inspect
  rw [h.report he hl hk hr hs]
  exact if_pos he

theorem on_time (h : Clear A C d B η x y ε (price ε) (extraFee L) w (w+k))
    (hl : gap x y ≤ splitAt x y+L) (hk : between x y < k+1)
    (hx : ∀ a, Value A C d B η x a (Scan.phase X a))
    (hy : ∀ a, Value A C d B η y a (Scan.phase Y a))
    (hR : 1 < R) (round : Bool) (i j : ℕ → Scan.Cut) :
    let a := joint x y-w
    let f := run (prompt R w round price) R ε (price ε) X Y i j
    a+w = joint x y ∧ f a = some (gap x y,splitAt x y) ∧ ∀ b < a, f b = none := by
  have ha := h.start (n := joint x y) le_rfl
  have he := Nat.sub_add_cancel h.space
  refine ⟨he,?_,?_⟩
  · exact (if_pos ha).trans (timely_pair h he hl hk
      (reading ha hR (hx _) round i) (reading ha hR (hy _) round j))
  intro b hb
  unfold run prompt
  split
  next hc =>
    exact waiting h hc (by omega) (reading hc hR (hx _) round i) (reading hc hR (hy _) round j)
  rfl

end
end Tidal.Letter.Online
