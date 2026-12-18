import Tidal.Bell.Watch

open Set Filter Topology Real MeasureTheory
namespace Tidal.Bell
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Letter
open Alert (Rounded)
open Budget (joint)
open Deadline (Clear extraFee)
open Echo (splitAt)
open Spelling (between)

variable {A C d B η ε x y r s z M H : ℝ} {a w k L J : ℕ}

def Rings (A C d B η x y : ℝ) (w : ℕ) (P : Detector) (cost : ℕ → ℝ) :=
  w ≤ joint x y ∧
    ∀ a, a+w ≤ joint x y → ∀ r s, Rounded A C d B η x (cost a) a r →
      Rounded A C d B η y (cost a) a s →
      P a r s = if a+w = joint x y then some (gap x y,splitAt x y) else none

theorem sharpen {p : ℕ × ℕ} (he : Alert.report a M r s = some p) {Z : ℝ}
    (h : M ≤ Z) : Alert.report a Z r s = some p := by
  have hc : Alert.confirmed M r s := by_contra fun hn => by
    rw [Alert.report,if_neg hn] at he
    cases he
  have hρ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg h)) (by norm_num : (0:ℝ) ≤ 4)
  have ht {u : ℝ} {i : ℕ} (hu : Alert.terminal u (4*exp (-M)) i) :
      Alert.terminal u (4*exp (-Z)) i :=
    (Alert.terminal_iff (by positivity)).mpr fun v hv =>
      (Alert.terminal_iff (by positivity)).mp hu v (hv.trans hρ)
  rw [Alert.report,if_pos hc] at he
  obtain ⟨i,j,⟨hr,hs,hg⟩,hn⟩ := hc
  have hz : Alert.confirmed Z r s := ⟨i,j,⟨ht hr,ht hs,hg⟩,hn.shrink (by positivity) hρ⟩
  rwa [Alert.report,if_pos hz]

/-- The same certificate works for all finer readings. -/
structure Ready (A C d B η x y : ℝ) (J w : ℕ) (M : ℝ) : Prop where
  space : w ≤ joint x y
  bits : Alert.split Prod.fst x y (gap x y)
  digits : Alert.split Prod.snd x y (splitAt x y)
  answer : let a := joint x y-w
           ∀ Z ≥ M, ∀ r s, Rounded A C d B η x Z a r → Rounded A C d B η y Z a s →
             read J a Z r s = some (gap x y,splitAt x y)

theorem ready (h : Clear A C d B η x y ε M (extraFee L) w (w+k))
    (hl : gap x y ≤ splitAt x y+L) (hk : between x y < k+1)
    (hi : J ≤ joint x y-w) {Z : ℝ} (hZ : M ≤ Z)
    (hu : Z ≤ 3*log (Resolution.count (joint x y-w))) :
    Ready A C d B η x y J w Z := by
  obtain ⟨_,v⟩ := h.window _ (h.start (n := joint x y) le_rfl)
    ((Nat.sub_le ..).trans (min_le_right ..))
  refine ⟨h.space,v.bits,v.digits,?_⟩
  dsimp only
  rintro W hW r s ⟨p,hp,hr⟩ ⟨q,hq,hs⟩
  rw [read,if_pos hi]
  have he := exp_le_exp.mpr (neg_le_neg (hZ.trans hW))
  exact sharpen (h.report (Nat.sub_add_cancel h.space) hl hk
    ⟨p,hp,hr.trans he⟩ ⟨q,hq,hs.trans he⟩) (le_min (hZ.trans hW) (hZ.trans hu))

theorem Ready.mono (h : Ready A C d B η x y J w M) {Z : ℝ} (hm : M ≤ Z) :
    Ready A C d B η x y J w Z :=
  {h with answer := fun _ hz => h.answer _ (hm.trans hz)}

theorem Ready.rings {cost : ℕ → ℝ} (h : Ready A C d B η x y J w (cost (joint x y-w)))
    (hu : Reliable A C d B η J) :
    Rings A C d B η x y w (watch w J cost) cost := by
  refine ⟨h.space,?_⟩
  intro a ha r s hr hs
  split
  next he =>
    have hh := h.answer
    rw [← he,Nat.add_sub_cancel] at hh
    have hv := hh _ le_rfl _ _ hr hs
    unfold read at hv
    unfold watch
    split at hv
    next hi =>
      rw [if_pos hi,Online.inspect,hv]
      exact if_pos he
    cases hv
  next he => exact hu.quiet h.bits h.digits (lt_of_le_of_ne ha he) hr hs

end
end Tidal.Bell
