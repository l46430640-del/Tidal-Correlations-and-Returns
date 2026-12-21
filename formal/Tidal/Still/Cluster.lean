import Tidal.Still.Ball

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Still
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Uniqueness
open scoped Classical
variable {o : Orbit} {a : Mark} {p r : ℝ → Plane} {q : Plane}
  {t u v x y s d z K U : ℝ}
def Lands (o : Orbit) (a : Mark) (z : ℝ) (q : Plane) :=
  Tendsto (path o a q) atTop (𝓝 (target z))

theorem Lands.near (h : Lands o a z q) (h0 : o.a = 0) (hm : a.m = 0) (hk : a.k = 0)
    (hl : Late o t) : dist (path o a q t) (target z) ≤ 256*width o t :=
  nearby hl (angle (flies h0 a q) hm hk h rfl hl.nonneg hl.width)
    (rest (flies h0 a q) hm hk h rfl hl.nonneg)

theorem Lands.unique {w : Plane} (h : Lands o a z q) (h' : Lands o a z w)
    (h0 : o.a = 0) (hm : a.m = 0) (hk : a.k = 0) : q = w := by
  simpa using Still.unique (flies h0 a q) (flies h0 a w) h h' hm hk rfl

theorem criterion (h : ∀ t, Late o t → dist (path o a q t) (target z) ≤ 257*width o t) :
    Lands o a z q := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hh := (vanishes o).const_mul 257
  rw [mul_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _ => dist_nonneg) ((is_late o).mono h)

variable {α : Type} {l : Filter α} {F : α → Plane}

def Tracks (o : Orbit) (a : Mark) (z : ℝ) (F : α → Plane) (l : Filter α) :=
  ∀ t, Late o t → ∀ᶠ y in l, dist (path o a (F y) t) (target z) ≤ 257*width o t

theorem Tracks.compact (h : Tracks o a z F l) :
    ∃ S : Set Plane, IsCompact S ∧ ∀ᶠ y in l, F y ∈ S := by
  obtain ⟨s,hs⟩ := (is_late o).exists
  have hp := (finite_drift a (State.chart o 0) hs.nonneg).proper
    (Liouville.continuous _ _ hs.nonneg)
  exact ⟨_,hp.isCompact_preimage (isCompact_closedBall (target z) (257*width o s)),h s hs⟩

theorem Tracks.lands (h : Tracks o a z F l) (hq : MapClusterPt q l F) : Lands o a z q := by
  apply criterion
  intro s hs
  have hc := Liouville.continuous a (State.chart o 0) hs.nonneg
  exact (isClosed_le (hc.dist (continuous_const (y := target z)))
    (continuous_const (y := 257*width o s))).mem_of_mapClusterPt hq (h s hs)

theorem Tracks.tendsto (h : Tracks o a z F l) (hq : Lands o a z q)
    (h0 : o.a = 0) (hm : a.m = 0) (hk : a.k = 0) : Tendsto F l (𝓝 q) := by
  obtain ⟨S,hS,hf⟩ := h.compact
  exact hS.tendsto_nhds_of_unique_mapClusterPt hf fun _ _ hg =>
    (h.lands hg).unique hq h0 hm hk

end
end Tidal.Still
