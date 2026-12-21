import Tidal.Snapshot.Direction
import Tidal.Landing.Cuts

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Snapshot
noncomputable section
open scoped NNReal

open Real Tidal.Frame Tides
open scoped ComplexConjugate Classical
variable {k t u v w x y d θ σ ρ : ℝ} {z : ℂ} {M : Mat}

open Turn
variable {o : Orbit}

variable {K κ c α : ℝ}

def gain (K κ : ℝ) (o : Orbit) (t θ : ℝ) :=
  (K*exp κ^2)^2/(4*lapse o t θ^2)

def readAt (o : Orbit) (t θ K κ σ : ℝ) := polar o t θ (gain K κ o t θ) σ

namespace Data
variable (a : Data)

def area (K : ℝ) := √(√(K^2*a.height/(4*a.ν*a.d^2)))
def strength (K κ : ℝ) := exp κ*a.area K/a.ratio

end Data

theorem area (ht : o.a ≤ t) (hs : σ^2 = 1) (hk : 0 < K) (κ θ : ℝ) :
    (readAt o t θ K κ σ).area K = exp (-Landing.clock o κ t) := by
  have hr := o.rpos ht
  have he := Surge.positive ht
  have hd := sqrt_pos.mpr (o.φpos ht)
  have hu := cone_pos (o.s t) θ
  have hf : exp (-Landing.clock o κ t) = o.R t/exp κ := by
    rw [Landing.clock,neg_add,exp_add,o.area_eq ht,exp_neg,div_eq_mul_inv]
  rw [hf,Data.area,readAt,height ht hs]
  apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
  rw [sq_sqrt (sqrt_nonneg _)]
  apply (sq_eq_sq₀ (sqrt_nonneg _) (sq_nonneg _)).mp
  have hp := lapse_pos ht θ
  simp only [polar,input,pose,gain]
  rw [sq_sqrt (by positivity)]
  simp only [lapse,mul_pow,root_sq]
  field_simp

theorem strength (ht : o.a ≤ t) (hs : σ^2 = 1) (hk : 0 < K) (κ θ : ℝ) :
    (readAt o t θ K κ σ).strength K κ = √(o.e t) := by
  have hr := o.rpos ht
  have he := sqrt_pos.mpr (Surge.positive ht)
  rw [Data.strength,area ht hs hk,readAt,normed ht hs,Landing.clock,neg_add,exp_add,
    o.area_eq ht,exp_neg]
  field_simp

end
end Tidal.Snapshot
