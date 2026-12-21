import Tidal.Island.Causal
import Tidal.Pilot.Shift

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Island
noncomputable section
open scoped NNReal

open Real LocalWave Weaver Quadrature
open scoped ContDiff ENat
variable {A B x y z t v C ρ P : ℝ} {W : Wave} {J K : Set ℝ}
  {g : World} {a : ℝ → ℝ} {u b : Values} {p : Point}
open Endpoint Strip
variable {q : ℝ} {n : ℤ} {m : Pilot.Charge} {α : ℝ → Pilot.Plane}
open scoped Matrix.Norms.Frobenius

structure Fall (g : World) (a : ℝ → ℝ) (q : ℝ) : Prop where
  ordered : 1 < q
  limit : ∃ L, Tendsto a atTop (𝓝 L)
  rate : Tendsto (deriv (height g a)) atTop (𝓝 (2*q))
  grows : ∃ B, StrictMonoOn (length g a) (Ici B)
  defined : ∀ᶠ t in atTop, Matrix.trace (tidal (scan g a t)^2) ≠ 0
  scalar : Tendsto (fun t => index (scan g a t)) atTop (𝓝 (Ranks.Kasner q:ℂ))

theorem stopping (hg : Solution P g) (ha : Causal g A a) (hq : 1 < q)
    (hl : ∃ L, Tendsto a atTop (𝓝 L)) (ht : Tendsto (scan g a) atTop (𝓝 (settled (2*q)))) :
    Fall g a q := by
  have hd := length_rate hg ha ht
  refine ⟨hq,hl,hd,?_,?_,?_⟩
  · obtain ⟨B,hB⟩ := eventually_atTop.mp ((eventually_ge_atTop A).and
      (hd.eventually (lt_mem_nhds (show 0 < 2*q by linarith))))
    have hm : StrictMonoOn (height g a) (Ici B) :=
      strictMonoOn_of_deriv_pos (convex_Ici _) (fun t hs =>
        (variation hg ha (hB t hs).1).1.continuousAt.continuousWithinAt)
        (fun _ hs => (hB _ (interior_subset hs)).2)
    refine ⟨B,fun _ hs _ hu h => ?_⟩
    exact sqrt_lt_sqrt (exp_pos _).le (exp_lt_exp.mpr (hm hs hu h))
  · exact (((tidal_continuous.pow 2).matrix_trace.continuousAt.tendsto).comp ht).eventually
      (eventually_ne_nhds (nonzero hq))
  rw [← index_eq (one_pos.trans hq)]
  exact (index_continuous (nonzero hq)).tendsto.comp ht

theorem periodic (hg : Solution P g) (t : ℝ) : Function.Periodic (reading g t) P := by
  have hp (x) : g.v (t,x+P) = g.v (t,x) := hg.driven.period ..
  have hw (x) : waves g t (x+P) = waves g t x := by
    simp only [waves,AreaWave.w,AreaWave.y,AreaWave.u,AreaWave.z,hp]
  have hd (x) (i) :
      deriv (fun s => waves g t s i) (x+P) = deriv (fun s => waves g t s i) x := by
    rw [← deriv_comp_add_const (fun s => waves g t s i)]
    simp only [hw]
  intro x
  simp only [reading,hw,World.twist,AreaWave.b,AreaWave.a,AreaWave.l,hp,hd]

theorem falling (hg : Solution P g) (hm : 0 < m.twist)
    (h : ∀ t ≥ A, Pilot.Flight (Pilot.metric g m) α t)
    (hx : Mosaic.Refuge A J g (α A 0+n • P)) :
    ∃ q ∈ J, Fall g (fun t => α t 0) q := by
  have hv := Pilot.valid hg hm
  have ha : Causal g A (fun t => α t 0) := fun t ht =>
    ⟨_,(h _ ht).dposition,(Pilot.Form.travel (hv.positive _) (hv.causal _) _).le⟩
  have hb : Causal g A (fun t => α t 0+n • P) := fun t ht =>
    ⟨_,((h _ ht).shift hv n).dposition,(Pilot.Form.travel (hv.positive _) (hv.causal _) _).le⟩
  obtain ⟨L,q,hL,hj,hq,he⟩ := destination hg hb hx
  refine ⟨q,hj,stopping hg ha hq ⟨L-n • P,?_⟩ ?_⟩
  · simpa using! hL.sub_const (n • P)
  exact he.congr' (.of_forall fun t => (periodic hg t).zsmul n _)

end
end Tidal.Island
