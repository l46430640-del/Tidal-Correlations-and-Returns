import Tidal.Snapshot.Forward
import Tidal.Surge.Ratio

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Snapshot
noncomputable section
open scoped NNReal

open Real Tidal.Frame Tides
open scoped ComplexConjugate Classical
variable {k t u v w x y d θ σ ρ : ℝ} {z : ℂ} {M : Mat}

open Turn
variable {o : Orbit}

namespace Data
variable (a : Data)

def ratio := √(a.C^2-a.j^2)
def height := (a.C-a.z.re*a.j)/a.ratio
def cosine := (a.j-a.z.re*a.C)/a.ratio/a.height
def sine := a.z.im/a.height

end Data

def polar (o : Orbit) (t θ k σ : ℝ) := input (pose o t θ) k √(o.e t) σ

theorem normed (ht : o.a ≤ t) (hs : σ^2 = 1) (θ k : ℝ) :
    (polar o t θ k σ).ratio = o.R t/√(o.e t) := by
  have hr := o.rpos ht
  have he := Surge.positive ht
  apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
  have h : (polar o t θ k σ).C^2-(polar o t θ k σ).j^2 = (o.R t/√(o.e t))^2 := by
    simp only [polar,input,pose,div_pow,mul_pow,Orbit.j,hs,one_mul,cosh_sq]
    ring
  rw [h,sq_sqrt (sq_nonneg _)]

theorem longitude (s θ : ℝ) :
    sinh s - tilt s θ*cosh s = cos θ*(1/cone s θ) := by
  have hh := cone_pos s θ
  rw [tilt]
  field_simp
  unfold cone
  linear_combination cos θ*cosh_sq_sub_sinh_sq s

theorem height (ht : o.a ≤ t) (hs : σ^2 = 1) (θ k : ℝ) :
    (polar o t θ k σ).height = 1/cone (o.s t) θ := by
  have hr := o.rpos ht
  have he := sqrt_pos.mpr (Surge.positive ht)
  rw [Data.height,normed ht hs,cone_inverse]
  simp only [polar,input,pose,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Tides.phase,Orbit.j]
  field_simp
  linear_combination -tilt (o.s t) θ * sinh (o.s t)*hs

theorem angles (ht : o.a ≤ t) (hs : σ^2 = 1) (θ k : ℝ) :
    (polar o t θ k σ).cosine = σ*cos θ ∧
    (polar o t θ k σ).sine = σ*sin θ := by
  have hr := o.rpos ht
  have he := sqrt_pos.mpr (Surge.positive ht)
  have hh := cone_pos (o.s t) θ
  rw [Data.cosine,Data.sine,height ht hs,normed ht hs]
  simp only [polar,input,pose,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Tides.phase,Orbit.j,Complex.mul_im,add_zero]
  have h₀ := longitude (o.s t) θ
  constructor
  · field_simp at h₀ ⊢
    linear_combination σ*h₀
  rw [spin]
  field_simp

end
end Tidal.Snapshot
