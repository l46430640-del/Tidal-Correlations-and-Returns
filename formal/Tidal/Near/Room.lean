import Tidal.Near.Level

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Pulse Shadow Tides Residue

/-! A growing window and room for a second one on either side.
L is measured in s, but the conclusion uses units of expansion. -/

def width (a : Train) (j : ℕ) := log (a.T (j-1))^2/2

structure Wide (a : Train) (j : ℕ) (C : ℝ) : Prop extends Controlled a C where
  complete : 0 < j
  marginL : 4*log (a.T (j-1))^2 ≤ a.T (j-1)
  small : 2*thin a j ≤ a.v j

namespace Wide

variable {a : Train} {j : ℕ} {C t u v : ℝ} (w : Wide a j C)
include w

theorem pos : 0 < width a j :=
  div_pos (pow_pos (log_pos (one_lt_two.trans_le (w.late.sizes (j-1)).1)) _) two_pos

theorem locate (hv : |v| ≤ 2*width a j) :
    level a j v ∈ arc a j ∧ coordinate a j (level a j v) = v :=
  at_level w.toControlled w.complete (by unfold width at hv; linarith only [hv,w.marginL,sq_nonneg (log (a.T (j-1)))])

theorem window (ht : t ∈ arc a j) (hv : |coordinate a j t| ≤ 2*width a j) :
    Window a j t C := by
  rw [abs_coordinate,width] at hv
  have h1 := (w.late.sizes (j-1)).1
  have h2 := a.time_mono.monotone (Nat.sub_le j 1)
  have hp : 0 < a.T (j-1) := two_pos.trans_le h1
  exact ⟨w.toControlled,ht,(show |a.o.s t| ≤ log (a.T (j-1))^2 by linarith only [hv]).trans
    (pow_le_pow_left₀ (log_nonneg (one_le_two.trans h1)) (log_le_log hp h2) 2),
    by linarith only [w.marginL,hv],w.small⟩

theorem room (ht : t ∈ arc a j) (hv : |coordinate a j t| ≤ width a j) :
    width a j/4 ≤ (t-a.o.a)*a.o.h t := by
  have hp := w.pos
  let u := level a j (-(2*width a j))
  obtain ⟨hu,he⟩ := w.locate (v := -(2*width a j)) (by rw [abs_neg,abs_of_pos (by positivity)])
  change u ∈ arc a j at hu
  change coordinate a j u = _ at he
  obtain ⟨hl,hr⟩ := abs_le.mp hv
  have hut := ((increasing a j).lt_iff_lt hu ht).mp (by linarith only [hl,he,hp])
  have win (v : ℝ) (hh : v ∈ uIcc u t) : Window a j v C := by
    have hx : v ∈ arc a j := uIcc_subset_Icc hu ht hh
    rw [uIcc_of_le hut.le] at hh
    have ha := (increasing a j).monotoneOn hu hx hh.1
    have hb := (increasing a j).monotoneOn hx ht hh.2
    exact w.window hx (abs_le.mpr ⟨he.ge.trans ha,by linarith only [hb,hr,hp]⟩)
  obtain ⟨x,hx,hx'⟩ := mean (t := u) (u := t)
    (fun x h => (a.o.flow x (active (win x h).arc)).hs)
  have hdiff : width a j ≤ (t-u)*|a.o.p x| := by
    have h := show width a j ≤ |coordinate a j t-coordinate a j u| from
      le_trans (by linarith only [hl,he]) (le_abs_self _)
    rw [coordinate,coordinate,← mul_sub,hx',abs_mul,abs_mul,
      abs_of_pos (sub_pos.mpr hut)] at h
    rcases (orientation a j).1 with hd|hd <;> simpa [hd] using h
  have hh := win t right_mem_uIcc
  have hH : 2*a.H j ≤ 4*a.o.h t := by
    have hf := (freeze w.tail ht hh.short).2
    linarith only [w.small,a.vlt j,(abs_le.mp hf).1]
  have hbound := (a.o.p_lt (active (win x hx).arc)).le.trans ((win x hx).bounds.2.trans hH)
  have h := hdiff.trans (mul_le_mul (sub_le_sub_left (active hu) t)
    hbound (abs_nonneg _) (sub_nonneg.mpr (active ht)))
  linarith only [h]

end Wide

variable {ι : Type} {l : Filter ι} {a : ι → Train} {j : ι → ℕ} {C : ℝ}

theorem width_top (hp : Tendsto (prev a j) l atTop) :
    Tendsto (fun i => width (a i) (j i)) l atTop :=
  ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_log_atTop.comp hp)).atTop_div_const two_pos

theorem wide (hc : ∀ᶠ i in l, Controlled (a i) C) (hj : ∀ᶠ i in l, 0 < j i)
    (hp : Tendsto (prev a j) l atTop) : ∀ᶠ i in l, Wide (a i) (j i) C := by
  filter_upwards [hc,hj,hp.eventually (Selection.log_dominated 2 4),tiny_drift hc hp]
    with i h h1 h2 h3 using ⟨h,h1,h2,h3⟩

end
end Tidal.Zoom
