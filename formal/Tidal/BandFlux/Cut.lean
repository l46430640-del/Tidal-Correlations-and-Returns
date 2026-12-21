import Tidal.BandFlux.Box

open Set Filter Topology Metric MeasureTheory
namespace Tidal.BandFlux
noncomputable section
open scoped NNReal

open Real Flux Areal
open Turn (State)
open scoped ENNReal Classical
variable {A N H L C T : ℝ} {B : Set ℝ} {S : Set Screen} {u v : Screen} {x : State}


open Turn.State

theorem narrow (hz : x 1 = 0) (hh : Turn.State.h x ≤ 1/2) :
    |contrast x| ≤ -(x 4) := by
  let X := gap x + (Turn.State.h x - 2*n x)
  let Y := gap x - (Turn.State.h x - 2*n x)
  have h := abs_lt.mp (gap_strict hz)
  have hp : 0 < X := by unfold X; linarith
  have hq : 0 < Y := by unfold Y; linarith
  have he : X*Y = φ x := by unfold X Y; linarith only [(gap_sq hz).2.1]
  have hg : gap x ≤ Turn.State.h x :=
    le_of_sq_le_sq (by linarith [(gap_sq hz).1,sq_nonneg (speed x)]) (hpos x).le
  have hx := log_nonpos hp.le (show X ≤ 1 by unfold X; linarith)
  have hy := log_nonpos hq.le (show Y ≤ 1 by unfold Y; linarith)
  have hl : log (X*Y) = x 4 := by rw [he]; exact log_exp _
  rw [log_mul hp.ne' hq.ne'] at hl
  change |log (X/Y)| ≤ _
  rw [log_div hp.ne' hq.ne']
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def Bounded (C : ℝ) (x : State) :=
  Turn.State.h x ≤ C/x 0 ∧ |x 4| ≤ C*x 0*log (x 0)^3

theorem range (hn : 2 ≤ N) (hc : 0 < C) (hl : 2*C ≤ N) (ht : x 0 ∈ Ico N (2*N))
    (hb : Bounded C x) (hz : x 1 = 0) (hp : x 2 ≠ 0) (hr : reading x ∈ B) :
    coordinates x ∈ portion N (2*C/N) (16*C*N*log N^3) B := by
  have hN : 0 < N := by linarith
  have hx := hN.trans_le ht.1
  have he := hb.1.trans (div_le_div_of_nonneg_left hc.le hN ht.1)
  have hh : Turn.State.h x ≤ 1/2 := he.trans ((div_le_iff₀ hN).mpr (by linarith))
  refine ⟨mem_box.mpr ⟨hr,⟨ht.1,ht.2.le⟩,?_,?_⟩,good hz hp⟩
  · change |signed x| ≤ _
    rw [magnitude hz hp,mul_div_assoc]
    exact bound hz he
  have hm : log (x 0) ≤ 2*log N := by
    simpa only [log_pow,Nat.cast_ofNat] using log_le_log hx (show x 0 ≤ N^2 by nlinarith [ht.2])
  have hh' := log_pos (show 1 < x 0 by linarith [ht.1])
  refine ((narrow hz hh).trans (neg_le_abs _)).trans (hb.2.trans ?_)
  linarith only [mul_le_mul (mul_le_mul_of_nonneg_left ht.2.le hc.le)
    (pow_le_pow_left₀ hh'.le hm 3) (by positivity) (by positivity)]

end
end Tidal.BandFlux
