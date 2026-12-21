import Tidal.Projection.Triad
import Tidal.Readout.Fingerprint

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Projection
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open Critical (third mixed Ray)
open scoped Classical Matrix
variable {M N U V : Mat} {t c : ℂ} {x y z : ℝ}

open Letter
variable {d : Readout.Reading}

/-- The pole coefficient uses the same two powers and three squared
moduli as the time reading, with no phase information. -/
def recover (d : Readout.Reading) :=
  let C := (d.hi-d.mid)^2 + (d.mid-d.lo)^2 + (d.hi-d.lo)^2
  let b := (d.P+√(d.P^2-2*C))/2
  (if d.fast then 9*(d.V/d.P)^3 else b^3/3)/(9*d.lo*d.mid*d.hi)

def proxy (M : Mat) (fast : Prop) := model M fast/‖third M‖^2

theorem product {u v w : ℂ} (hs : Spectral.Sorted (Dial.I M) (Dial.J M) v u w) :
    ‖third M‖^2 = 9*‖u‖^2*‖v‖^2*‖w‖^2 := by
  have h : third M = 3*(v*u*w) := by
    rw [hs.prod,Dial.J,mul_div_cancel₀ _ (by norm_num : (3:ℂ) ≠ 0)]
    rfl
  rw [h,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
  ring

theorem recovery (h : d.From M) : recover d = proxy M d.fast := by
  obtain ⟨u,v,w,hs,rfl⟩ := h
  simp only [recover,proxy,model,base,slack,gaps_sorted M hs,product hs]

def magnitude (M : Mat) := (‖third (foot M)‖/‖third M‖)^2

theorem evaluated (hd : d.From M) (hf : third M ≠ 0) :
    magnitude M/recover d - 1 = defect M d.fast := by
  rw [magnitude,recovery hd,proxy,div_pow,div_div_div_cancel_right₀
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hf)),defect]

theorem positive (hd : d.From M) (hf : third M ≠ 0) (he : |defect M d.fast| < 1) :
    third (foot M) ≠ 0 ∧ 0 < magnitude M ∧ 0 < recover d := by
  rw [← evaluated hd hf,abs_lt] at he
  have hh : 0 < magnitude M/recover d := by linarith
  have hp : 0 < magnitude M ∧ 0 < recover d := by
    rcases div_pos_iff.mp hh with h|h
    · exact h
    exact (not_lt.mpr (sq_nonneg _) h.1).elim
  refine ⟨fun hn => ?_,hp⟩
  simp [magnitude,hn] at hp

end
end Tidal.Projection
