import Tidal.HorizonGap.Defect

open Set Filter Topology Metric MeasureTheory
namespace Tidal.HorizonGap
noncomputable section
open scoped NNReal

open Real Turn Homogeneous Quadrature Landing Reduced Horizon LongWave
open scoped ENNReal
variable {o : Orbit} {g G : World} {A B C P L κ c θ F t s u x a b δ α β : ℝ}
  {R V : ℝ → ℝ}

/-- Vertical comparison at the same area time. At a node the conserved
momentum is exactly the absolute value of the incident momentum. -/
structure Twin (o : Orbit) (κ P : ℝ) (g : World) : Prop extends Branch P g where
  same : density g (clock o κ o.a) = o.n o.a
  axial : momentum g (clock o κ o.a)^2 = o.e o.a
  equal : energy g (clock o κ o.a) = o.h o.a

theorem twin (o : Orbit) (κ : ℝ) (hp : 0 < P) (f Q : ℝ) :
    ∃ g, Twin o κ P g ∧ Homogeneous.twist g (clock o κ o.a) = Landing.twist o o.a ∧
      g.f (clock o κ o.a,0) = f ∧ g.q (clock o κ o.a,0) = Q := by
  have he : 0 < o.e o.a := o.active
  have hn := o.npos le_rfl
  let A := clock o κ o.a
  obtain ⟨g,hg,h₁,h₂,h₃,h₄,h₅⟩ := Homogeneous.start hp hn
    (div_pos (sqrt_pos.mpr he) hn) A (Landing.twist o o.a) f Q
  have ha : momentum g A^2 = o.e o.a := by
    rw [momentum,h₁,h₂,mul_div_cancel₀ _ hn.ne',sq_sqrt he.le]
  refine ⟨g,⟨hg,h₁,ha,?_⟩,h₃,h₄,h₅⟩
  have hf : Homogeneous.φ g A = o.φ o.a := by
    apply Real.log_injOn_pos (twist_pos g A) (o.φpos le_rfl)
    rw [log_twist,h₃,h₁,Landing.twist]; ring
  have hh := Homogeneous.constraint g A
  rw [h₁,ha,hf] at hh
  change energy g A = o.h o.a
  apply mul_left_cancel₀ hn.ne'
  linarith only [hh,o.constraint le_rfl]

def vertical (o : Orbit) (κ : ℝ) (g : World) (t : ℝ) := density g (clock o κ t)
def elapsed (o : Orbit) (t : ℝ) := o.T t-o.T o.a
def error (o : Orbit) (κ : ℝ) (g : World) (t : ℝ) :=
  exp (-2*elapsed o t)*(vertical o κ g t-o.n t)

theorem d_elapsed (ht : o.a ≤ t) : HasDerivAt (elapsed o) (o.n t) t :=
  (o.dT ht).sub_const _

theorem d_density (ht : o.a ≤ t) :
    HasDerivAt o.n (2*o.n t*(o.n t-o.h t)+o.e t/2) t := by
  apply (o.flow t ht).hn.congr_deriv
  linarith only [o.constraint ht]

namespace Twin
variable (h : Twin o κ P g)
include h

theorem d_vertical (ht : o.a ≤ t) :
    HasDerivAt (vertical o κ g)
      (o.n t*(2*(vertical o κ g t-o.h o.a)+o.e o.a/(2*vertical o κ g t))) t := by
  apply ((h.dn _).comp t ((o.dT ht).add_const κ)).congr_deriv
  have hd := Homogeneous.constraint g (clock o κ t)
  rw [h.H_eq _ (clock o κ o.a),h.p_eq _ (clock o κ o.a),h.equal,h.axial,Homogeneous.φ] at hd
  have hx := positive g (clock o κ t)
  rw [vertical]
  change -(density g (clock o κ t))*strength g (clock o κ t)*o.n t = _
  rw [mul_comm _ (o.n t)]
  congr 1
  field_simp
  linarith only [hd]

theorem d_error (ht : o.a ≤ t) :
    HasDerivAt (error o κ g)
      (exp (-2*elapsed o t)*defect o t/2-o.e o.a/(2*vertical o κ g t)*error o κ g t) t := by
  apply (((d_elapsed ht).const_mul (-2)).exp.mul ((h.d_vertical ht).sub (d_density ht))).congr_deriv
  have hx : 0 < vertical o κ g t := positive ..
  simp only [error,defect,Pi.sub_apply]
  field_simp
  ring

theorem zero : error o κ g o.a = 0 := by simp [error,vertical,h.same]

end Twin

end
end Tidal.HorizonGap
