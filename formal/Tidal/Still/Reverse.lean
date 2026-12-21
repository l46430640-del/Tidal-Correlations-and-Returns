import Tidal.Still.Cluster

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Still
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Uniqueness
open scoped Classical
variable {o : Orbit} {a : Mark} {p r : ℝ → Plane} {q : Plane}
  {t u v x y s d z K U : ℝ}
def reverse (o : Orbit) (a : Mark) (t z : ℝ) : Plane :=
  Function.invFun (sheet a (State.chart o 0) t) (target z)

theorem solve (ht : 0 ≤ t) : path o a (reverse o a t z) t = target z :=
  Function.rightInverse_invFun (bijective a (State.chart o 0) ht).2 _

theorem finite_near (h0 : o.a = 0) (hm : a.m = 0) (hk : a.k = 0)
    (hl : Late o t) (hu : t ≤ u) :
    dist (path o a (reverse o a u z) t) (target z) ≤ 256*width o t := by
  have hp := flies h0 a (reverse o a u z)
  have he := solve (o := o) (a := a) (z := z) (hl.nonneg.trans hu)
  have hz : path o a (reverse o a u z) u 1 = 0 := by rw [he];rfl
  apply nearby hl _ (finite hp hm hk hz hl.nonneg hu)
  have hc := finite_close hp hm hk hz hl.nonneg hl.width hu
  rw [he] at hc
  exact hc

variable {α : Type} {l : Filter α} {F : α → Plane} {g : α → ℝ}

theorem varies (hz : Tendsto g l (𝓝 z))
    (h : ∀ t, Late o t → ∀ᶠ y in l, dist (path o a (F y) t) (target (g y)) ≤ 256*width o t) :
    Tracks o a z F l := by
  intro t ht
  filter_upwards [h t ht,Metric.tendsto_nhds.mp ((target_cont.tendsto _).comp hz)
    _ (positive ht.time)] with y hy he
  apply (dist_triangle _ (target (g y)) _).trans
  change dist (target (g y)) (target z) < _ at he
  linarith only [hy,he]

theorem reverse_tracks {f : α → ℝ} (h0 : o.a = 0) (hm : a.m = 0) (hk : a.k = 0)
    (hf : Tendsto f l atTop) (hz : Tendsto g l (𝓝 z)) :
    Tracks o a z (fun y => reverse o a (f y) (g y)) l := by
  apply varies hz
  intro t ht
  exact (hf.eventually (eventually_ge_atTop t)).mono fun _ hu => finite_near h0 hm hk ht hu

theorem prescribe (h0 : o.a = 0) (hm : a.m = 0) (hk : a.k = 0) (z : ℝ) :
    ∃! q, Lands o a z q := by
  have h := reverse_tracks h0 hm hk (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)
    (tendsto_const_nhds (x := z))
  obtain ⟨S,hS,hf⟩ := h.compact
  obtain ⟨q,_,hq⟩ := hS.exists_mapClusterPt (u := fun t => reverse o a t z) (f := atTop)
    (le_principal_iff.mpr hf)
  exact ⟨q,h.lands hq,fun _ hw => hw.unique (h.lands hq) h0 hm hk⟩

end
end Tidal.Still
