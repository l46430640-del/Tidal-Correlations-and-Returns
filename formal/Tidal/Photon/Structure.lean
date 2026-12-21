import Tidal.Photon.Maps

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

def Shape (F : Space → Space) :=
  ∀ z, (F z).1 = (F (z.1,0)).1 ∧ (F z).2 = z.2 + (F (z.1,0)).2

theorem scale_shape {F G : Space → Space} {j : Plane → Plane → Plane} {f : Plane → ℝ → ℝ}
    (hb : Bundle F j f) (ha : a ≠ 0) (he : ∀ z, G (scale a z) = scale a (F z)) : Shape G := by
  intro z
  obtain ⟨y,rfl⟩ := (homothety ha).surjective z
  change (G (scale a y)).1 = (G (scale a (y.1,0))).1 ∧
    (G (scale a y)).2 = y.2 + (G (scale a (y.1,0))).2
  rw [he,he]
  have hh := hb.shape y
  have hk := hb.shape (y.1,0)
  exact ⟨by rw [hh,hk]; rfl,congrArg Prod.snd hh⟩

variable (h : Travel o l) {u : unitInterval}

theorem massive_shape (ha : a ≠ 0) (c : ℝ) (u : unitInterval) : Shape (evolve h c u a) := by
  rcases readings h 0 u with rfl | ⟨t,ht,he,_⟩
  · obtain ⟨g⟩ := exists_gauge h.zero c
    exact scale_shape (h.shape g) (abs_ne_zero.mpr ha) (positive_end h ha g)
  exact scale_shape (Optical.shape h.zero ht c) (abs_ne_zero.mpr ha)
    (positive_time h ha c ht he)

theorem vary_mass (c : ℝ) (u : unitInterval) (hz : z ∈ alive a) :
    Tendsto (fun b => evolve h c u b z) (𝓝[≠] a) (𝓝 (evolve h c u a z)) :=
  ((varying h c u hz).comp (x := a) (f := fun b => (b,z)) (by fun_prop)).continuousWithinAt

theorem triangular (c : ℝ) (u : unitInterval) (a : ℝ) : Shape (evolve h c u a) := by
  by_cases ha : a = 0
  case neg => exact massive_shape h ha c u
  subst a
  intro z
  by_cases hz : z ∈ alive 0
  case neg =>
    have hn : (z.1,(0:Plane)) ∉ alive 0 := hz
    simp [evolve,hz,hn]
  have hz' : (z.1,(0:Plane)) ∈ alive 0 := hz
  have hf := vary_mass h c u hz
  have ht := vary_mass h c u hz'
  exact ⟨tendsto_nhds_unique_of_eventuallyEq hf.fst_nhds ht.fst_nhds
    (by filter_upwards [self_mem_nhdsWithin] with b hb; exact (massive_shape h hb c u z).1),
    tendsto_nhds_unique_of_eventuallyEq hf.snd_nhds (ht.snd_nhds.const_add z.2)
    (by filter_upwards [self_mem_nhdsWithin] with b hb; exact (massive_shape h hb c u z).2)⟩

end
end Tidal.Photon
