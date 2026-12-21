import Tidal.Photon.Family

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

/-- In compactified optical time the mass coordinate stays fixed. -/
def slice (h : Travel o l) (c : ℝ) (u : unitInterval) (p : StateSpace) : StateSpace :=
  (p.1,evolve h c u p.1 p.2)

def epoch (o : Orbit) (l t : ℝ) := projIcc _ _ zero_le_one (dial o l t)

variable (h : Travel o l) {p : StateSpace}

theorem at_epoch_eq (c : ℝ) (u : unitInterval) (hp : p.2 ∈ alive p.1) :
    slice h c u p = together h c p u :=
  Prod.ext rfl (live h c u hp)

theorem smooth_family (g : FinalGauge o c) (hr : mechanical g (slice h c 1 p).2 ≠ 0) :
    ContDiffAt ℝ ∞ (together h c) p := by
  have hp := (live_iff h c 1 p.1 p.2).mp (live_of_free g hr p.1)
  rw [at_epoch_eq h _ _ hp] at hr
  exact whole h g hp hr

theorem jets (g : FinalGauge o c) (n : ℕ)
    {K : Set (StateSpace × (Fin n → StateSpace))} (hk : IsCompact K)
    (hs : ∀ v ∈ K, mechanical g (slice h c 1 v.1).2 ≠ 0) :
    TendstoUniformlyOn
      (fun t v => iteratedFDeriv ℝ n (slice h c (epoch o l t)) v.1 v.2)
      (fun v => iteratedFDeriv ℝ n (slice h c 1) v.1 v.2) atTop K := by
  apply Volterra.jets (G := fun y t => slice h c (epoch o l t) y) (dial_clock h).limit hk
  intro v hv
  have hp := (live_iff h c 1 v.1.1 v.1.2).mp (live_of_free g (hs v hv) v.1.1)
  refine ⟨together h c,smooth_family h g (hs v hv),?_⟩
  filter_upwards [open_domain.mem_nhds (show v.1 ∈ {p : StateSpace | p.2 ∈ alive p.1} from hp)]
    with y hy
  exact ⟨fun t _ => (at_epoch_eq h c (epoch o l t) hy).symm,(at_epoch_eq h c 1 hy).symm⟩

include h in
theorem epoch_limit : Tendsto (epoch o l) atTop (𝓝 1) := by
  have he : projIcc (0:ℝ) 1 zero_le_one 1 = (1:unitInterval) := projIcc_val _ 1
  exact he ▸ ((continuous_projIcc.tendsto _).comp (dial_clock h).limit)

end
end Tidal.Photon
