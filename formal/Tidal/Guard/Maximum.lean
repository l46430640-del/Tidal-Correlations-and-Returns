import Tidal.Guard.Amplification

open Set Filter Topology Real
namespace Tidal.Guard
noncomputable section
open Tides Spectral Optics Precision Cost
open scoped Matrix Matrix.Norms.Frobenius

/-- The instrument may enforce the pointwise linear identities on
the two tides. The unconstrained ball has the same leading error. -/
structure Reports where
  allowed : Set Mat
  closed : IsClosed allowed
  tides : ∀ N, Tide N → N ∈ allowed

def Reports.all : Reports := ⟨univ,isClosed_univ,fun _ _ => mem_univ _⟩

def Reports.physical : Reports where
  allowed := {N | Tide N}
  closed := by
    have hs : IsClosed {N : Mat | Nᵀ = N} :=
      isClosed_eq continuous_id.matrix_transpose continuous_id
    have ht : IsClosed {N : Mat | Matrix.trace N = 0} :=
      isClosed_eq continuous_id.matrix_trace continuous_const
    rw [show {N | Tide N} = {N : Mat | Nᵀ = N} ∩ {N : Mat | Matrix.trace N = 0} by
      ext N; exact ⟨fun h => ⟨h.sym,h.free⟩,fun h => ⟨h.1,h.2⟩⟩]
    exact hs.inter ht
  tides _ h := h

variable {M : Mat} {r e : ℝ}

def Reports.Worst (D : Reports) (M N : Mat) (r : ℝ) :=
  N ∈ D.allowed ∧ weight (M-N) ≤ r*clearance M ∧ invariant N ≠ 0 ∧
    ∀ P ∈ D.allowed, weight (M-P) ≤ r*clearance M →
      ‖special P-special M‖ ≤ ‖special N-special M‖

theorem Amplifies.maximum (h : Amplifies M r e) (D : Reports) :
    ∃ N, D.Worst M N r ∧ (1-30*e)*gain r*‖special M‖ ≤ ‖special N-special M‖ ∧
      ‖special N-special M‖ ≤ (1+100*e)*gain r*‖special M‖ := by
  let _ := FiniteDimensional.proper ℝ Mat
  let U := Metric.closedBall M (r*clearance M) ∩ D.allowed
  have hu (N : Mat) : N ∈ U ↔ weight (M-N) ≤ r*clearance M ∧ N ∈ D.allowed := by
    rw [Precision.frobenius,← dist_eq_norm,dist_comm]
    exact Iff.rfl
  have ht (j : ℕ) : Continuous (fun N : Mat => Matrix.trace (N^j)) :=
    (continuous_id.pow j).matrix_trace
  have hc : ContinuousOn (fun N => ‖special N-special M‖) U := by
    intro N hN
    have hv : ContinuousAt special N :=
      (continuousAt_const.mul ((ht 3).continuousAt.pow 2)).div
        ((ht 2).continuousAt.pow 3) (pow_ne_zero _ (h.1 N ((hu _).mp hN).1).1)
    exact (hv.sub continuousAt_const).norm.continuousWithinAt
  obtain ⟨P,hP,hD,_,hl⟩ := h.2
  have hp := (hu P).mpr ⟨hD.le,D.tides P hP⟩
  have hh : IsCompact U := (isCompact_closedBall ..).inter_right D.closed
  obtain ⟨N,hN,hn⟩ := hh.exists_isMaxOn ⟨P,hp⟩ hc
  obtain ⟨hd,ha⟩ := (hu N).mp hN
  obtain ⟨hv,hb⟩ := h.1 N hd
  exact ⟨N,⟨ha,hd,hv,fun V hv he => hn ((hu V).mpr ⟨he,hv⟩)⟩,hl.trans (hn hp),hb⟩

/-- The maximum itself, with an explicit relative remainder.
There is no dependence on the distance of r to either endpoint. -/
theorem Moments.maximum (b : Moments M) (p : Tide M) (D : Reports)
    (hs : 6000000 ≤ ‖special M‖) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ N, D.Worst M N r ∧
      |‖special N-special M‖/(gain r*‖special M‖)-1| ≤ 100*(6/‖special M‖)^(1/3:ℝ) := by
  let e := (6/‖special M‖)^(1/3:ℝ)
  have ht : 0 < ‖special M‖ := by linarith
  have he : 0 < e := by unfold e; positivity
  have hq : e^3 = 6/‖special M‖ := by
    unfold e
    rw [← rpow_mul_natCast (by positivity),
      show (1/3:ℝ)*(↑(3:ℕ):ℝ) = 1 by norm_num,rpow_one]
  have hl : e ≤ 1/100 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [hq,div_le_iff₀ ht]
    linarith
  have hh : 6 ≤ e^3*‖special M‖ := by rw [hq,div_mul_cancel₀ _ ht.ne']
  obtain ⟨N,hN,h₁,h₂⟩ := (b.high p he hl hh hr.1.le hr.2).maximum D
  have hp := mul_pos (gain_pos hr.1 hr.2) ht
  refine ⟨N,hN,abs_le.mpr ⟨?_,?_⟩⟩
  · rw [le_sub_iff_add_le,le_div_iff₀ hp]
    linarith only [h₁,mul_pos he hp]
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  linarith only [h₂]

end
end Tidal.Guard
