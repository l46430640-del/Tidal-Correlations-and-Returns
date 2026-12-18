import Tidal.Taub.Events

open Set Filter Topology Real
namespace Tidal.Taub
noncomputable section
open Turn Tidal.Frame
open scoped Classical Matrix

open Tides

namespace Transition
variable {m : Profile} {q k a b : ℝ}

def μ (m : Profile) (a b u : ℝ) := Cuts.mu a b (m.Z u)
def side (m : Profile) (a b u : ℝ) := Cuts.side a b (m.y u)

variable (e : Transition m q k a b)
include e

theorem arc (u : ℝ) :
    ‖μ m a b u‖ = q ∧
    0 < m.P*m.z*(μ m a b u).im ∧
    ‖1+μ m a b u‖^2 = side m a b u := by
  obtain ⟨hd,_,hx,hy,hi,_⟩ := Cuts.geometry e.positive
    (e.gaps.1.trans e.gaps.2) e.sum (e.norm u)
  have hq := zero_lt_one.trans e.ordered
  unfold μ
  refine ⟨(sq_eq_sq₀ (norm_nonneg _) hq.le).mp ?_,?_,?_⟩
  · rw [← Complex.normSq_eq_norm_sq]
    exact hx.trans e.ratio
  · rw [hi]
    have hp : 0 < m.P*m.z*(m.Z u).im := by
      have hz : m.zeta u ≠ 0 := e.nz u
      change 0 < m.P*m.z*m.zeta u
      rw [(e.profile u).2.2] at hz ⊢
      rw [← mul_div_assoc,← sq]
      exact div_pos (sq_pos_of_ne_zero (left_ne_zero_of_mul
        (by simpa only [div_eq_mul_inv] using hz))) (mul_pos two_pos (cosh_pos _))
    rw [← mul_div_assoc,← mul_assoc]
    exact div_pos (mul_pos hp (sub_pos.mpr (e.gaps.1.trans e.gaps.2))) (mul_pos e.positive hd)
  rw [← Complex.normSq_eq_norm_sq]
  exact hy

theorem endpoints :
    Cuts.side a b (-k) = (q+1)^2 ∧ Cuts.side a b k = (q-1)^2 := by
  have hb := e.positive
  have hk := e.radius
  have ht := e.small
  have hq : b*q^2 = a := by rw [sq,← mul_assoc,e.second,mul_comm,← e.first]
  constructor <;> rw [Cuts.side,div_eq_iff (by first | positivity | nlinarith)]
  · linear_combination 4*e.product-(1+2*k)*e.sum-(1+2*k)*hq-2*(1+2*k)*e.second
  linear_combination 4*e.product-(1-2*k)*e.sum-(1-2*k)*hq+2*(1-2*k)*e.second

theorem falling : StrictAnti (side m a b) :=
  fun _ y h => Cuts.side_decreases e.positive (e.gaps.1.trans e.gaps.2) e.sum
    (e.monotone h) (by linarith only [(e.bounds y).2,e.small])

theorem remaining (u : ℝ) :
    q-1 < ‖1+μ m a b u‖ ∧ ‖1+μ m a b u‖ < q+1 := by
  have hg : k < 1/2 := by linarith only [e.small]
  have hq := e.ordered
  have hs {x y : ℝ} := @Cuts.side_decreases a b e.positive (e.gaps.1.trans e.gaps.2) e.sum x y
  obtain ⟨hl,hr⟩ := e.bounds u
  constructor
  · rw [← sq_lt_sq₀ (sub_nonneg.mpr hq.le) (norm_nonneg _),(e.arc u).2.2,← e.endpoints.2]
    exact hs hr hg
  rw [← sq_lt_sq₀ (norm_nonneg _) (by linarith : 0 ≤ q+1),(e.arc u).2.2,← e.endpoints.1]
  exact hs hl (hr.trans hg)

theorem covers {d : ℝ} (hd : d ∈ Ioo (q-1) (q+1)) :
    ∃! u, ‖1+μ m a b u‖ = d := by
  have hq := e.ordered
  have hp : 0 < d := (sub_pos.mpr hq).trans hd.1
  have hh : ContinuousOn (Cuts.side a b) (Icc (-k) k) := by
    have hb := e.positive
    unfold Cuts.side
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
    exact (mul_pos hb (by linarith only [hx.2,e.small])).ne'
  have hl : Cuts.side a b k < d^2 := by
    rw [e.endpoints.2,sq_lt_sq₀ (sub_nonneg.mpr hq.le) hp.le]
    exact hd.1
  have hr : d^2 < Cuts.side a b (-k) := by
    rw [e.endpoints.1,sq_lt_sq₀ hp.le (by linarith)]
    exact hd.2
  obtain ⟨x,⟨hx,hy⟩,he⟩ := intermediate_value_Icc' (by linarith only [e.radius]) hh
    (show d^2 ∈ Icc _ _ from ⟨hl.le,hr.le⟩)
  obtain ⟨u,hu,_⟩ := e.onto (v := x)
    ⟨hx.lt_of_ne (by rintro rfl; exact hr.ne' he),hy.lt_of_ne (by rintro rfl; exact hl.ne he)⟩
  have hf : side m a b u = d^2 := by rw [side,hu,he]
  refine ⟨u,(sq_eq_sq₀ (norm_nonneg _) hp.le).mp ((e.arc u).2.2.trans hf),?_⟩
  intro v hv
  exact e.falling.injective (((e.arc v).2.2.symm.trans (congrArg (· ^ 2) hv)).trans hf.symm)

end Transition

end
end Tidal.Taub
