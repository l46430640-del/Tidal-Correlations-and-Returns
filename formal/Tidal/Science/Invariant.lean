import Tidal.Science.Independence

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! A complex invariant of the actual vacuum curvature. In any
orthonormal frame the parity correction fixes the orientation. -/

open Rigidity Vacuum
variable {g : Weaver.Metric} {o : Orbit} {c l r δ d C σ ε t : ℝ} {u : Flux.Base} {D : Set ℝ}

def invariant (g : Weaver.Metric) (y : Base) :=
  Matrix.trace (Gauge.canonical g (Weaver.radius y)^2)

theorem corrected (s : Weaver.Cylinder g) (y : Base) {e : Frame.Axis → Boost.Four}
    (h : Gauge.Ortho e) :
    Gauge.parity e (Matrix.trace (Symmetry.matrix g 1 (Weaver.radius y) e ^ 2)) = invariant g y := by
  rw [Symmetry.matrix_eq s (Weaver.radius_pos _),Gauge.trace_power _ _ h,Gauge.equiv]
  rfl

theorem identifies (s : Weaver.Cylinder g) {x : Base}
    (h : Local g o c x.1 x.2) (ht : x ∈ active o) :
    invariant g (inArea o x) = scalar o x := by
  have ha : o.a ≤ x.1 := le_of_lt ht
  have he : Weaver.radius (inArea o x) = site o x.1 x.2 := Prod.ext (o.area_eq ha) rfl
  have hv := unit_direction 0
  rw [← corrected s _ (Boost.orthonormal hv),Symmetry.reading s (Weaver.radius_pos _),
    he,h.reading_eq s ha hv,Rigidity.observed hv,Gauge.parity,if_pos (Gauge.proper hv)]
  rfl

def independent (g : Weaver.Metric) (U : Set Base) :=
  Rank U (fun y => (invariant g y).re) (fun y => (invariant g y).im)

namespace Worldline
variable (z : World u c l r ε)

theorem local_in {x : Base} (hx : x ∈ region z.space o c) :
    Local z.g o c x.1 x.2 := by
  obtain ⟨t,y⟩ := x
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with p hp h
  unfold Match site
  rw [← o.area_eq h]
  exact hp.2

theorem rank_in_region (o : Orbit) : independent z.g (chart o (region z.space o c)) := by
  have he {y : Base} (hy : y ∈ chart o (region z.space o c)) :
      invariant z.g y = scalar o (inRadial o y) := by
    have h := identifies z.regular (local_in z hy.2) (later hy.1)
    rwa [show inArea o (inRadial o y) = y from Prod.ext (Causal.parameter_eq (le_of_lt hy.1)) rfl] at h
  exact (area_rank (interior_subset.trans inter_subset_left) isOpen_interior
    (Rigidity.restrict z.space o c)).congr (chart_open isOpen_interior)
      (fun _ hy => congrArg Complex.re (he hy)) (fun _ hy => congrArg Complex.im (he hy))

theorem nearby {θ : ℝ → ℝ} (hp : Domain.patch z.space o c θ) (ht : o.a < t) :
    ∃ᶠ y : Base in 𝓝 (o.T t,θ t),
      LinearIndependent ℝ ![fderiv ℝ (fun x => (invariant z.g x).re) y,
        fderiv ℝ (fun x => (invariant z.g x).im) y] := by
  have hx : (o.T t,θ t) ∈ chart o (region z.space o c) := by
    refine ⟨o.T_strict (mem_Ici.mpr le_rfl) ht.le ht,?_⟩
    change inRadial o (inArea o (t,θ t)) ∈ region z.space o c
    rw [radial_area (show (t,θ t) ∈ active o from ht)]
    exact Rigidity.covers hp ht
  obtain ⟨_,_,_,hd,hi⟩ := rank_in_region z o
  exact (mem_closure_iff_frequently.mp (hd hx)).mono hi

end Worldline

theorem Family.spacetime_rank (p : Family δ d C σ l c u D) :
    independent (p.world 0).g {y : Base | u 0 < y.1} := by
  have he : chart (p.f 0).o (active (p.f 0).o) = {y : Base | u 0 < y.1} := by
    rw [← Domain.launch_T p.experiment.base.1]
    exact Subset.antisymm inter_subset_left fun _ hy => ⟨hy,later hy⟩
  have h := Worldline.rank_in_region (p.world 0) (p.f 0).o
  rwa [p.entire,he] at h

end
end Tidal.Letter
