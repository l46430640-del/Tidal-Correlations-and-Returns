import Tidal.Photon.Equicontinuity
import Tidal.Photon.Ascoli

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

abbrev Scene (o : Orbit) (c l : ℝ) := unitInterval × tracks o c l
abbrev Reading := unitInterval × ℝ × Space

def observe (o : Orbit) (c l : ℝ) (p : Scene o c l) : Reading :=
  (p.1,p.2.val.1,p.2.val.2 p.1)

theorem observed (o : Orbit) (c l : ℝ) : Continuous (observe o c l) := by
  unfold observe
  fun_prop

theorem span (u v : unitInterval) : dist u v ≤ 1 := by
  change dist (u:ℝ) (v:ℝ) ≤ 1
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [u.2.1,u.2.2,v.2.1,v.2.2]

/-- Reading a ray at any epoch, including its endpoint, is proper on
the entire closed graph, even before removing the zero section. -/
theorem proper (h : Travel o l) (c : ℝ) : IsProperMap (observe o c l) := by
  obtain ⟨g⟩ := exists_gauge h.zero c
  refine isProperMap_iff_isCompact_preimage.mpr ⟨observed ..,?_⟩
  intro S hs
  obtain ⟨A,ha⟩ := hs.exists_bound_of_continuousOn (f := fun p => p.2) (by fun_prop)
  obtain ⟨B,hb⟩ := hs.exists_bound_of_continuousOn
    (f := fun p => pace g p.2.1 (p.2.2.1.1 0) * l)
    (((pace_continuous g).comp continuous_snd).mul continuous_const).continuousOn
  have hk := (isCompact_closedBall (0:ℝ) A).prod (ascoli (E := Space) (A+B.toNNReal) B.toNNReal)
  have ht : IsClosed (tracks o c l) := isClosed_closure
  refine (isCompact_univ.prod (ht.isProperMap_subtypeVal.isCompact_preimage hk)).of_isClosed_subset
    (hs.isClosed.preimage (observed ..)) ?_
  rintro ⟨u,⟨⟨b,X⟩,hx⟩⟩ hz
  change (u,b,X u) ∈ S at hz
  obtain ⟨he,hf⟩ := max_le_iff.mp (show max ‖b‖ ‖X u‖ ≤ A from ha _ hz)
  have hh : pace g b ((X u).1.1 0) * l ≤ B.toNNReal :=
    (le_abs_self _).trans ((hb _ hz).trans (le_coe_toNNReal _))
  rw [all_momenta h hx u 0] at hh
  have hl : LipschitzWith B.toNNReal X := LipschitzWith.of_dist_le_mul fun v w =>
    (lipschitz h g hx v w).trans (mul_le_mul_of_nonneg_right hh dist_nonneg)
  refine ⟨mem_univ _,show b ∈ closedBall (0:ℝ) A from by simpa [mem_closedBall] using he,?_,hl⟩
  intro v
  have he' := dist_triangle (0 : Space) (X u) (X v)
  rw [dist_zero_left,dist_zero_left] at he'
  apply he'.trans
  exact add_le_add hf ((hl.dist_le_mul _ _).trans
    (mul_le_of_le_one_right (by positivity) (span _ _)))

end
end Tidal.Photon
