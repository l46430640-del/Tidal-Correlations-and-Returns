import Tidal.Balance.Alarm
import Tidal.Scale.Similarity

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

open Spelling (Neighbor)
open Echo (splitAt)
open Warning (error)

variable {A d δ σ l x r : ℝ} {j w : ℕ} {S R U : Set ℝ} {f : ℝ → ℝ} {D : ℕ → ℝ}

def bad (j : ℕ) (δ : ℝ) (D : ℕ → ℝ) (R : Set ℝ) (x y : ℝ) :=
  Neighbor x y ∧ ((enough (error j) δ (D (splitAt x y)) ∧ exposed j D x y) ∨
    gaussMap^[splitAt x y+1] y ∈ R)

def allowance (j : ℕ) (δ : ℝ) := (1+δ)*(error j+4*δ)

theorem allowance_small {α : ℝ} (ha : error j < α) :
    ∃ n : ℕ, allowance j (1/(n+1:ℝ)) < α := by
  have ht : Tendsto (allowance j) (𝓝 0) (𝓝 (error j)) := by
    have hc : Continuous (allowance j) := by unfold allowance; fun_prop
    simpa [allowance] using hc.tendsto 0
  exact ((ht.comp tendsto_one_div_add_atTop_nhds_zero_nat).eventually
    (gt_mem_nhds ha)).exists

theorem enough_late (hδ : 0 < δ) (j w : ℕ) :
    ∀ᶠ n in atTop, enough (error j) δ (threshold w n) := by
  filter_upwards [(threshold_top w).eventually (eventually_ge_atTop 3),
    (threshold_top w).eventually (eventually_ge_atTop ((error j+δ)*10002/δ))]
    with n hn ht
  exact ⟨hn,(div_le_iff₀' hδ).mp ht⟩

theorem total (hx : Entropy.Point x) (hs : Streak.Sign σ) (hr : 0 < r)
    (hj : 0 < j) (hδ : 0 < δ) (hR : phase.real R ≤ δ)
    (ha : ∀ y ∈ S, σ*(y-x) ∈ Ioo 0 r ∧ bad j δ D R x y) :
    volume S ≤ ENNReal.ofReal ((error j+4*δ)*r) := by
  let P := {y | enough (error j) δ (D (splitAt x y)) ∧ exposed j D x y}
  have hu := phase_rate (A := S ∩ P) (D := D) hx hs hr hj hδ
    (fun _ hy => ⟨(ha _ hy.1).1,(ha _ hy.1).2.1,hy.2⟩)
  have hv := exceptional (A := S \ P) (R := R) hx hs hr (fun y hy =>
    ⟨(ha _ hy.1).1,(ha _ hy.1).2.1,(ha _ hy.1).2.2.resolve_left hy.2⟩)
  have he := price_pos hj
  rw [← inter_union_sdiff S P]
  refine (measure_union_le ..).trans ((add_le_add hu hv).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [mul_le_mul_of_nonneg_right hR hr.le])

/-- Transfer the same bound in either direction of a calibrated
spatial chart. No measurability of the bad inputs is needed. -/
theorem spatial (hc : Scale.Calibrated A σ S f) (hl : l ∈ S)
    (hd : 1 ≤ d) (hu : Scale.Similar f l d δ U)
    (ht : ∀ ε ∈ U, l+ε ∈ S) (hr : 0 < r) (hj : 0 < j)
    (hδ : 0 < δ) (hR : phase.real R ≤ δ) :
    volume (Ioo 0 r ∩ {ε | ε ∈ U ∧ bad j δ D R (f l) (f (l+ε))}) ≤
      ENNReal.ofReal (allowance j δ*r) := by
  let F (ε : ℝ) := f (l+ε)
  let V := Ioo 0 r ∩ {ε | ε ∈ U ∧ bad j δ D R (f l) (F ε)}
  have hp : 0 < d := by linarith
  have hh := Spelling.pull (F := F) (S := V) (show 0 ≤ 1/d by positivity)
  have hv : volume V ≤ ENNReal.ofReal (1/d) * volume (F '' V) := by
    apply hh
    intro a ha b hb
    rw [one_div,inv_mul_eq_div,le_div_iff₀ hp,mul_comm]
    exact (hu a (.inr ha.2.1) b (.inr hb.2.1)).1
  have hb : ∀ y ∈ F '' V, σ*(y-f l) ∈ Ioo 0 ((1+δ)*d*r) ∧ bad j δ D R (f l) y := by
    rintro _ ⟨ε,⟨⟨h₁,h₂⟩,ha,hb⟩,rfl⟩
    have h := (hu ε (.inr ha) 0 (mem_insert ..)).2
    rw [add_zero,sub_zero,abs_of_pos h₁] at h
    refine ⟨⟨hc.oriented hl (ht ε ha) (lt_add_of_pos_right _ h₁),?_⟩,hb⟩
    have hσ : |σ| = 1 := by rcases hc.1 with rfl|rfl <;> norm_num
    refine (le_abs_self _).trans_lt ?_
    rw [abs_mul,hσ,one_mul]
    exact h.trans_lt (mul_lt_mul_of_pos_left h₂ (by positivity))
  have hm := total (hc.2.2 _ hl).1 hc.1 (by positivity) hj hδ hR hb
  refine hv.trans ((mul_le_mul_right hm _).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by unfold allowance; field_simp))

end
end Tidal.Balance
