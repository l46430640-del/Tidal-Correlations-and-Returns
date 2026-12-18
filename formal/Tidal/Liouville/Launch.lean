import Tidal.Particle.Flow
import Tidal.Zoom.Stability

open Set Filter Topology Real
namespace Tidal.Liouville
noncomputable section
open Turn Particle Particle.Sky MeasureTheory
open scoped Classical ENNReal

/-! Adjoin the conserved momenta as two constant coordinates.
Continuity for the augmented system lets us remove a single null
set in phase space, without assuming that sections of an arbitrary
exceptional set suffice for Fubini. -/

abbrev Launch := Plane × Plane
def label (c : ℝ) (m : Plane) : Mark := ⟨c,m 0,m 1⟩

namespace Joint
abbrev Space := Plane × Phase
def field (c : ℝ) (p : Space) : Space := (0,joint (label c p.1) p.2)
def atTime (c t : ℝ) (p : Space) : Space := (p.1,flow (label c p.1) t p.2)

theorem smooth (c : ℝ) : ContDiff ℝ 1 (field c) :=
  contDiff_const.prodMk ((State.smooth.comp contDiff_snd.fst).prodMk
    (varying_move (fun z : Space => label c z.1) contDiff_snd contDiff_const
      ((contDiff_apply ℝ ℝ 0).comp contDiff_fst) ((contDiff_apply ℝ ℝ 1).comp contDiff_fst)))

@[simp] theorem start (c : ℝ) (p : Space) : atTime c 0 p = p := by simp [atTime]

theorem continuous (c : ℝ) {t : ℝ} (ht : 0 ≤ t) : Continuous (atTime c t) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hd (q : Space) (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (fun u => atTime c u q) (field c (atTime c s q)) s := by
    rw [uIcc_of_le ht] at hs
    exact (hasDerivAt_const s q.1).prodMk (dflow _ _ hs.1)
  obtain ⟨M,hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn (HasDerivAt.continuousOn (hd p))
  obtain ⟨K,hK⟩ := (smooth c).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : Space) (M+1))
  have he : Tendsto (fun q => ‖q-p‖*exp (K*|t|)) (𝓝 p) (𝓝 0) := by
    simpa using ((tendsto_id (α := Space) (x := 𝓝 p)).sub_const p).norm.mul_const (exp (K*|t|))
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [he.eventually_lt_const one_pos] with q hq
  simpa only [start] using Zoom.compare hK (hd q) (hd p) hM (by simpa only [start] using hq)

end Joint

theorem continuous_path (o : Orbit) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun z : Launch => path o (label c z.1) z.2 t) :=
  ((Joint.continuous c ht).comp (continuous_fst.prodMk
    (continuous_const.prodMk continuous_snd))).snd.snd

end
end Tidal.Liouville
