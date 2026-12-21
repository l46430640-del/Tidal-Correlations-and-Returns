import Tidal.Photon.Simple

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

variable (h : Travel o l)

/-- The full skew product, up to and including the terminal slice. -/
def admissible := {p : Reading | p.2.2 ∈ alive p.2.1}

def family (c : ℝ) : admissible ≃ₜ admissible where
  toFun p := ⟨(p.1.1,p.1.2.1,evolve h c p.1.1 p.1.2.1 p.1.2.2),
    (live_iff h c _ _ _).mpr p.2⟩
  invFun p := ⟨(p.1.1,p.1.2.1,inverse h c p.1.1 p.1.2.1 p.1.2.2),back_live h c _ p.2⟩
  left_inv p := Subtype.ext (Prod.ext rfl (Prod.ext rfl (two_sided h c _ _ _)))
  right_inv p := Subtype.ext (Prod.ext rfl (Prod.ext rfl (right h c _ _ _)))
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine (continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.fst.prodMk ?_))
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (forward_continuous h c p.1.1 p.2).comp (x := p) (f := Subtype.val) continuousAt_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    refine (continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.fst.prodMk ?_))
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (back_continuous h c p.1.1 p.2).comp (x := p) (f := Subtype.val) continuousAt_subtype_val

def homeo (c : ℝ) (u : unitInterval) (a : ℝ) : alive a ≃ₜ alive a where
  toFun z := ⟨evolve h c u a z,(live_iff h c _ _ _).mpr z.2⟩
  invFun z := ⟨inverse h c u a z,back_live h c _ z.2⟩
  left_inv z := Subtype.ext (two_sided h c u a z)
  right_inv z := Subtype.ext (right h c u a z)
  continuous_toFun := ((show ContinuousOn (evolve h c u a) (alive a) from
    fun _ hz => (evolves h c u hz).continuousWithinAt).domRestrict).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (back_continuous h c u z.2).comp (x := z)
      (f := fun y : alive a => (u,a,y.val)) (by fun_prop)

@[simp] theorem homeo_value (c : ℝ) (u : unitInterval) (a : ℝ) (z : alive a) :
    (homeo h c u a z).val = evolve h c u a z := rfl

@[simp] theorem family_value (c : ℝ) (p : admissible) :
    (family h c p).val = (p.1.1,p.1.2.1,evolve h c p.1.1 p.1.2.1 p.1.2.2) := rfl

end
end Tidal.Photon
