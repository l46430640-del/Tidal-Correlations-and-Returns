import Tidal.Balance.Predict
import Tidal.Bell.Rings

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

open Entropy (Point digit cyl word Q Q_pos)
open Crossover (gap branch continuous_branch)
open Echo (splitAt)
open Deadline (Clear extraFee)
open Watch.Horizon (Matches)

variable {A C d B η x y z ε M Z ρ r s : ℝ} {w k L a : ℕ}

/-- Reading an entire interval through the split controls the
uncertainty *after* the split, even at rational central readings. -/
theorem tail_bound (hx : Point x) (hr : 0 < r)
    (hm : ∀ z, |z-x| ≤ 8*r → Matches x z w)
    (hs : |s-x| ≤ 4*r) (hs' : |s-x| ≤ ρ*r) :
    |gaussMap^[w+1] x-gaussMap^[w+1] s| ≤ ρ := by
  obtain ⟨u,hu,hu₁,hu₂⟩ := exists_irrational_btwn (show x-8*r < x-4*r by linarith)
  obtain ⟨v,hv,hv₁,hv₂⟩ := exists_irrational_btwn (show x+4*r < x+8*r by linarith)
  have ha {t : ℝ} (ht : Irrational t) (hd : |t-x| ≤ 8*r) :
      t ∈ cyl x (w+1) ∧ |x-t| ≤ 1/(Q x (w+1))^2 := by
    have hh := hm t hd
    have hp : Point t := ⟨hh.1,ht⟩
    have he : Deviation.Agree (w+1) x t := by
      intro i hi
      apply PNat.eq
      exact congrArg (max 1) (hh.2 i (by omega)).2.symm
    exact ⟨by rw [cyl,Deviation.same_word.mp he]; exact hp.mem _,
      (Watch.diameter hx hp he).trans (Entropy.len_bounds _ _).2⟩
  obtain ⟨hu',hd⟩ := ha hu (abs_le.mpr (by constructor <;> linarith))
  have hv' := (ha hv (abs_le.mpr (by constructor <;> linarith))).1
  have hh : IsPreconnected (cyl x (w+1)) :=
    isPreconnected_Ioo.image (branch x (w+1))
      ((continuous_branch _ _ le_rfl).mono Ioo_subset_Icc_self)
  have hc : s ∈ cyl x (w+1) := by
    apply hh.ordConnected.uIcc_subset hu' hv'
    rw [uIcc_of_le (by linarith : u ≤ v)]
    rw [abs_le] at hs
    constructor <;> linarith
  have hQ := Q_pos x (w+1)
  have hp : 4*r * Q x (w+1)^2 ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (le_trans (by linarith [le_abs_self (x-u)]) hd)
  have hρ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hs') hr
  obtain ⟨t,ht,he⟩ := hc
  have hc' := Deviation.cancel_word (word x (w+1)).val (word x (w+1)).property.2 ht
  rw [(word x (w+1)).property.1] at hc'
  have ht' : gaussMap^[w+1] s = t := by rw [← he]; exact hc'
  rw [ht']
  refine (Scale.coarse hx rfl ht he.symm).2.trans ?_
  rw [abs_sub_comm]
  linarith only [mul_le_mul_of_nonneg_right hs' (sq_nonneg (Q x (w+1))),
    mul_le_mul_of_nonneg_left hp hρ]

theorem readable (h : Clear A C d B η x y ε M (extraFee L) w (w+k))
    (ha : a+w = splitAt x y) (hz : z ∈ ({x,y} : Set ℝ)) :
    ∀ t, |t-gaussMap^[a] z| ≤ 8*exp (-M) → Matches (gaussMap^[a] z) t w := by
  have hh := h.start (n := splitAt x y) (min_le_right ..)
  rw [← ha,Nat.add_sub_cancel] at hh
  have hi := (Nat.le_add_right a w).trans_eq ha
  have hp := h.price a hh
  intro t ht
  exact (h.read a hh hi z hz w ((Deadline.flat _ _ _ hp).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right ..)) hp.le).trans
      (le_add_of_nonneg_right (Deadline.extraFee_pos L)))) t ht).1

theorem read_pair (h : Clear A C d B η x y ε M (extraFee L) w (w+k))
    (ha : a+w = splitAt x y) (hd : Alert.split Prod.snd x y (splitAt x y))
    (hz : M ≤ Z) (hm : 4*exp (-Z) ≤ ρ*exp (-M))
    (hr : |r-gaussMap^[a] x| ≤ 4*exp (-Z)) (hs : |s-gaussMap^[a] y| ≤ 4*exp (-Z)) :
    Alert.Found Prod.snd r s (4*exp (-Z)) w ∧
    digit r w = digit x (a+w) ∧ digit s w = digit y (a+w) ∧
    |gaussMap^[splitAt x y+1] y-gaussMap^[w+1] s| ≤ ρ := by
  have he := exp_le_exp.mpr (neg_le_neg hz)
  have hp := readable h ha (show x ∈ ({x,y} : Set ℝ) by simp)
  have hq := readable h ha (show y ∈ ({x,y} : Set ℝ) by simp)
  have h₁ := Alert.certain.of_bound hr (fun _ ht => hp _ (by linarith only [he,ht]))
  have h₂ := Alert.certain.of_bound hs (fun _ ht => hq _ (by linarith only [he,ht]))
  refine ⟨(Alert.found_iff hd (by omega) hr hs).mpr ⟨h₁,h₂,ha⟩,
    congrArg Prod.snd (h₁.read hr w le_rfl),congrArg Prod.snd (h₂.read hs w le_rfl),?_⟩
  rw [← ha,add_assoc,add_comm a,Function.iterate_add_apply]
  exact tail_bound (h.points.2.iter a) (exp_pos _) hq (by linarith only [hs,he]) (hs.trans hm)

end
end Tidal.Balance
