import Tidal.Still.Zero

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Still
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Uniqueness
open scoped Classical
variable {o : Orbit} {a : Mark} {p r : ℝ → Plane} {q : Plane}
  {t u v x y s d z K U : ℝ}
theorem speed (ht : o.a ≤ t) (hl : width o t ≤ 1)
    (hv : |v| ≤ 4*(o.R t/o.h t)) (x : ℝ) :
    |o.R t * (v/red (o.s t) x v)| ≤ 16*spend o t := by
  have hh := o.hpos ht
  have hs := o.rpos ht
  have hi := Mild.velocity_bound ht hv x
  apply (hi.trans (mul_le_mul_of_nonneg_left (area_wave ht hl) (by positivity))).trans_eq
  have h := active ht
  unfold spend width
  field_simp
  rw [sq_sqrt h.le]
  ring

theorem angular (hp : Flight o a p) (hm : a.m = 0) (hk : a.k = 0)
    (ht : 0 ≤ t) (hl : width o t ≤ 1) (hv : |vertical o p t| ≤ 4*(o.R t/o.h t)) :
    ∃ b c, HasDerivAt (fun t => p t 0) b t ∧
      HasDerivAt (fun t => 32*allowance o t) c t ∧ |b| ≤ -c := by
  have hx := hp.zero.le.trans ht
  obtain ⟨_,hd,he⟩ := dallowance hx
  refine ⟨_,_,(Uniqueness.flow hp hm hk ht).1,hd.const_mul _,?_⟩
  exact (speed hx hl hv _).trans (by linarith only [he])

theorem reach (hp : Flight o a p) (hm : a.m = 0) (hk : a.k = 0)
    (ht : 0 ≤ t) (hl : width o t ≤ 1) (hu : t ≤ u)
    (hv : ∀ w ∈ Icc t u, |vertical o p w| ≤ 4*(o.R w/o.h w)) :
    |p t 0-p u 0| ≤ 32*allowance o t-32*allowance o u :=
  variation (f := fun t => p t 0) (g := fun t => 32*allowance o t)
    hu fun w hw => angular hp hm hk (ht.trans hw.1)
      ((thinner (hp.zero.le.trans ht) hw.1).trans hl) (hv w hw)

end
end Tidal.Still
