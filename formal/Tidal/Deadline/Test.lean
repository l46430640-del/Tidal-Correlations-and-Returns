import Tidal.Deadline.Clear

open Set Filter Topology Real MeasureTheory
namespace Tidal.Deadline
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Budget (joint)
open Echo (splitAt)

variable {A C d B η x y ε M L K z r s : ℝ} {a w W : ℕ}

theorem Clear.start (h : Clear A C d B η x y ε M L w W) {n : ℕ} (hn : joint x y ≤ n) :
    2*log (m ε) ≤ (↑(n-w):ℝ) := by
  rw [Nat.cast_sub (h.space.trans hn)]
  exact le_sub_iff_add_le.mpr (h.early.trans (Nat.cast_le.mpr hn))

theorem Clear.scan (h : Clear A C d B η x y ε M 0 w W)
    (v : Alert.Window A C d B η x y ε K a) (ha : 2*log (m ε) ≤ a) (hb : a ≤ splitAt x y)
    (hz : z ∈ ({x,y} : Set ℝ)) (hr : Alert.Rounded A C d B η z M a r) :
    digit r W = digit z (a+W) ∧
      preview (gaussMap^[W] r) = flag (gaussMap^[a+(W+1)] z) := by
  have hu := v.rounded h.precision hz hr
  have hh := h.read a ha hb _ hz W (by rw [add_zero]; exact flat _ _ _ (h.price a ha))
    r (by linarith only [hu,exp_pos (-M)])
  refine ⟨(hh.1.2 _ le_rfl).2.trans ?_,hh.2⟩
  rw [digit,digit,add_comm a,Function.iterate_add_apply]

theorem Clear.digits (h : Clear A C d B η x y ε M 0 W w) (ha : 2*log (m ε) ≤ a)
    (hb : a+w ≤ splitAt x y)
    (hr : Alert.Rounded A C d B η x M a r) (hs : Alert.Rounded A C d B η y M a s) :
    digit r w ≠ digit s w ↔ a+w = splitAt x y := by
  have he : a ≤ splitAt x y := by omega
  obtain ⟨K,v⟩ := h.window a ha he
  rw [(h.scan v ha he (by simp) hr).1,(h.scan v ha he (by simp) hs).1]
  constructor
  · intro hd
    exact hb.antisymm (le_of_not_gt fun hu => v.digits.2 _ hu hd)
  intro hn
  rw [hn]
  exact v.digits.1

def order (F H : Bool × Bool) : Ordering :=
  if F.1 = H.1 then .gt else if F.2 && H.2 then .lt else .eq

private theorem which (hx : Point x) (hy : Point y) (he : Agree (splitAt x y) x y)
    (hg : Alert.split Prod.fst x y (gap x y)) (hn : Alert.split Prod.snd x y (splitAt x y)) :
    order (flag (gaussMap^[joint x y] x)) (flag (gaussMap^[joint x y] y)) =
      compare (gap x y) (splitAt x y) := by
  have hb : bit (gaussMap^[gap x y] x) ≠ bit (gaussMap^[gap x y] y) := hg.1
  rcases lt_trichotomy (gap x y) (splitAt x y) with h|h|h
  · have h₁ := Streak.twin hx hy he (i := gap x y) hg.1 _ le_rfl h
    have h₂ := Streak.twin hy hx he.symm (i := gap x y) (Ne.symm hg.1) _ le_rfl h
    rw [Budget.joint,min_eq_left h.le,flag_eq (hx.iter _),flag_eq (hy.iter _)]
    change order (_,decide (digit x (gap x y) = 2)) (_,decide (digit y (gap x y) = 2)) = _
    simp [order,hb,h₁,h₂,Nat.compare_eq_lt.mpr h]
  · have hd : digit x (gap x y) ≠ digit y (gap x y) := h.symm ▸ hn.1
    have hf : ¬ (digit x (gap x y) = 2 ∧ digit y (gap x y) = 2) :=
      fun hv => hd (hv.1.trans hv.2.symm)
    rw [Budget.joint,min_eq_left h.le,flag_eq (hx.iter _),flag_eq (hy.iter _)]
    change order (_,decide (digit x (gap x y) = 2)) (_,decide (digit y (gap x y) = 2)) = _
    simp [order,hb,hf,Nat.compare_eq_eq.mpr h]
  have hb' : bit (gaussMap^[splitAt x y] x) = bit (gaussMap^[splitAt x y] y) :=
    not_ne_iff.mp (hg.2 _ h)
  simp only [Budget.joint,min_eq_right h.le,order,flag,hb',if_true,Nat.compare_eq_gt.mpr h]

/-- One fewer full digit is needed to name the first observable,
including a simultaneous split at the known earlier date. -/
theorem Clear.order (h : Clear A C d B η x y ε M 0 (w+1) w) (he : a+(w+1) = joint x y)
    (hr : Alert.Rounded A C d B η x M a r) (hs : Alert.Rounded A C d B η y M a s) :
    Deadline.order (preview (gaussMap^[w] r)) (preview (gaussMap^[w] s)) =
      compare (gap x y) (splitAt x y) := by
  have ha := h.start (n := joint x y) le_rfl
  rw [← he,Nat.add_sub_cancel] at ha
  have hb : a ≤ splitAt x y := (Nat.le_add_right ..).trans (he.trans_le (min_le_right ..))
  obtain ⟨_,v⟩ := h.window a ha hb
  rw [(h.scan v ha hb (by simp) hr).2,(h.scan v ha hb (by simp) hs).2,he]
  exact which h.points.1 h.points.2 h.agree v.bits v.digits

end
end Tidal.Deadline
