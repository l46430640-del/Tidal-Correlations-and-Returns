import Tidal.Periods.Chart

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Periods
noncomputable section
open scoped NNReal

open scoped Classical ContDiff ENNReal
variable {E X I : Type} [AddCommGroup E] [TopologicalSpace E]
  [MeasureSpace E]
  [TopologicalSpace X] [MeasureSpace X] [InvolutiveNeg I]
  {π₀ : E → X} {D : Set E} {δ : I → E} {F : E → E}

open Pilot (Plane jump Deck)
open Scattering (Space)
open Transport
variable {P : ℝ} {s : Geometry.Model} {r : Replica.Reference} {T l : ℝ} {μ : Plane}

local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

local instance : Measure.IsAddRightInvariant (volume : Measure Space) := by
  constructor
  intro z
  have hc (q : Plane) := measurePreserving_add_right (volume : Measure Plane) q
  exact (((hc z.1.1).prod (hc z.1.2)).prod (hc z.2)).map_eq

def fullMap (P : ℝ) (M : Space → Space) := project (mark P) M
def reduced (P : ℝ) (f : Plane → Plane) := project (plane P) f

variable (h : Radial s r) (hw : Optical.Travel r.o l)
include h

theorem finite (hT : s.A ≤ T) :
    let _ : Fact (0 < s.P) := ⟨s.period⟩
    let M := fullMap s.P (flow s T)
    (∀ z, M (mark s.P z) = mark s.P (flow s T z)) ∧
    MeasurePreserving M volume volume ∧
    ∃ e : Phase s.P ≃ₜ Phase s.P, (e : Phase s.P → Phase s.P) = M ∧
      (e.symm : Phase s.P → Phase s.P) = fullMap s.P (inverse s T) := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  obtain ⟨e,he,hi,_⟩ := h.finite_homeo hT
  have hc : Continuous (flow s T) := he ▸ e.continuous
  have hd := respects (flow_deck hT)
  obtain ⟨f,hf,hg⟩ := (full s.P).homeomorphism hd he
  rw [hi] at hg
  exact ⟨(full s.P).commutes hd,(full s.P).preserves hd hc (h.volume hT),f,hf,hg⟩

include hw

theorem arrival :
    let _ : Fact (0 < s.P) := ⟨s.period⟩
    let M := fullMap s.P (finish s)
    (∀ z, M (mark s.P z) = mark s.P (finish s z)) ∧
    Continuous M ∧ Function.Surjective M ∧ MeasurePreserving M volume volume ∧
    ∀ y, Tendsto (fun T => fullMap s.P (flow s T) y) atTop (𝓝 (M y)) := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  have hd := respects (h.finish_deck hw)
  have hc := h.continuous hw
  refine ⟨(full s.P).commutes hd,(full s.P).descends hd hc,(full s.P).surjective hd (h.onto hw),
    (full s.P).preserves hd hc (h.preserves hw),fun y => ?_⟩
  obtain ⟨z,rfl⟩ := (full s.P).onto y
  obtain ⟨g⟩ := Scattering.exists_gauge h.zero r.offset
  rw [show fullMap s.P (finish s) (mark s.P z) = _ from (full s.P).commutes hd z]
  apply (((full s.P).continuous.tendsto _).comp (h.ends hw g z).1).congr'
  filter_upwards [eventually_ge_atTop s.A] with T hT
  exact ((finite h hT).1 z).symm

theorem transverse (μ : Plane) :
    let _ : Fact (0 < s.P) := ⟨s.period⟩
    let f := reduced s.P (endPlane s μ)
    (∀ q, f (plane s.P q) = plane s.P (endPlane s μ q)) ∧
    Continuous f ∧ Function.Surjective f ∧ MeasurePreserving f volume volume ∧
    ∀ y, Tendsto (fun T => reduced s.P (evolve s μ T) y) atTop (𝓝 (f y)) := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  have hd := on_plane (h.end_deck hw μ)
  have hc : Continuous (endPlane s μ) :=
    (slice_continuous (h.continuous hw) μ).congr (fun q => by rw [slice,(h.coordinates hw _).1])
  have c := cylinder s.P
  refine ⟨c.commutes hd,c.descends hd hc,c.surjective hd (h.plane_onto hw μ),
    c.preserves hd hc (h.plane_area hw μ),fun y => ?_⟩
  obtain ⟨q,rfl⟩ := c.onto y
  rw [show reduced s.P (endPlane s μ) (plane s.P q) = _ from c.commutes hd q]
  apply ((c.continuous.tendsto _).comp (h.plane hw μ q)).congr'
  filter_upwards [eventually_ge_atTop s.A] with T ht
  exact (c.commutes (on_plane (evolve_deck ht μ)) q).symm

theorem homeo (hi : ∀ a, Function.Injective (Liouville.endpoint r.o a)) :
    let _ : Fact (0 < s.P) := ⟨s.period⟩
    (∃ e : Phase s.P ≃ₜ Phase s.P, (e : Phase s.P → Phase s.P) = fullMap s.P (finish s) ∧
      (e.symm : Phase s.P → Phase s.P) = fullMap s.P (back s)) ∧
    ∀ μ, ∃ f : Cylinder s.P ≃ₜ Cylinder s.P,
      (f : Cylinder s.P → Cylinder s.P) = reduced s.P (endPlane s μ) := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  obtain ⟨e,he,hh⟩ := h.homeomorphism hw hi
  obtain ⟨f,hf,hg⟩ := (full s.P).homeomorphism (respects (h.finish_deck hw)) he
  rw [hh] at hg
  refine ⟨⟨f,hf,hg⟩,fun μ => ?_⟩
  obtain ⟨k,hk,_⟩ := (h.backward hw hi).2 μ
  obtain ⟨v,hv,_⟩ := (cylinder s.P).homeomorphism (on_plane (h.end_deck hw μ)) hk
  exact ⟨v,hv⟩

end
end Tidal.Periods
