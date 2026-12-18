import Tidal.Mixing.Strong
import Tidal.Science.JointTest

open Set Filter Topology Real
namespace Tidal.Tube
noncomputable section
open BianchiIX MeasureTheory Deviation Calibration
open Pencil (hit era)
open Mixing (I J γ)
open scoped Classical ENNReal

/-! The ideal residual on a product of Gauss phases. The late
reading gives an inverse bound at every height, even at the pole. -/

def P (x : ℝ) := -hit ((1+x)^2)
def E (y : ℝ) := era ((1+y)^2)
def F (x y : ℝ) := residual (P x) (E y)

variable {x y z : ℝ}

theorem q_range (hx : x ∈ J) : 1+x ∈ Ioc (1:ℝ) 2 :=
  ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem sq_range (hx : x ∈ J) : (1+x)^2 ∈ Ioc (1:ℝ) 4 :=
  (reciprocal (q_range hx)).1

theorem E_gt (hx : x ∈ J) : 1 < E x := Ranks.higher hx

theorem P_ge (hx : x ∈ J) : 4 ≤ P x := by
  obtain ⟨hh,he,_⟩ := polynomial (sq_range hx)
  rw [P,he]
  have h : early (1/3) = 4 := by norm_num [early]
  rw [← h]
  have : 0 < 1/((1+x)^2-1) := by linarith
  unfold early
  gcongr

theorem P_mono (hx : x ∈ J) (hy : y ∈ J) (h : x ≤ y) : P y ≤ P x := by
  obtain ⟨_,he,_⟩ := polynomial (sq_range hx)
  obtain ⟨_,hf,_⟩ := polynomial (sq_range hy)
  have ha := sub_pos.mpr (sq_range hx).1
  have hb := sub_pos.mpr (sq_range hy).1
  have ht := hx.1
  simp only [P,he,hf,early]
  gcongr

theorem E_slope (hx : x ∈ J) (hy : y ∈ J) (h : x ≤ y) :
    3*(y-x) ≤ E x-E y := by
  have hp := slope (q_range hx) (q_range hy)
  rw [add_sub_add_left_eq_sub,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at hp
  have he : E y ≤ E x := h.eq_or_lt.elim (fun e => by rw [e])
    fun e => (Ranks.decrease hx.1 e hy.2.le).le
  have hb : |hit ((1+x)^2)-hit ((1+y)^2)| ≤ 8/3 * |E x-E y| :=
    (stable (sq_range hx) (sq_range hy)).2
  rw [abs_of_nonneg (sub_nonneg.mpr he)] at hb
  linarith only [hp,hb]

theorem diagonal (hx : x ∈ J) : F x x = 0 := ideal (sq_range hx).1

theorem vertical (hx : x ∈ J) (hy : y ∈ J) (hz : z ∈ J) (h : y ≤ z) :
    3*(z-y) ≤ F x z-F x y := by
  have hp : 0 < P x := by linarith [P_ge hx]
  have he := one_pos.trans (E_gt hz)
  have ht := E_slope hy hz h
  have hh : E z ≤ E y := by linarith
  have hw : root (P x) (E z) ≤ root (P x) (E y) := by unfold root; gcongr
  unfold F Calibration.residual
  linarith only [ht,hw]

theorem inverse (hx : x ∈ J) (hy : y ∈ J) (hz : z ∈ J) :
    3*|z-y| ≤ |F x z-F x y| := by
  rcases le_total y z with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (vertical hx hy hz h).trans (le_abs_self _)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm (F x z)]
  exact (vertical hx hz hy h).trans (le_abs_self _)

end
end Tidal.Tube
