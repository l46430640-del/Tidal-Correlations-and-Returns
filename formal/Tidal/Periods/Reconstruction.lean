import Tidal.Periods.Slices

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

variable (h : Radial s r)
include h

theorem finite_slice (hT : s.A ≤ T) (μ : Plane) :
    ∃ f : Cylinder s.P ≃ₜ Cylinder s.P,
      (f : Cylinder s.P → Cylinder s.P) = reduced s.P (evolve s μ T) ∧
      (f.symm : Cylinder s.P → Cylinder s.P) = reduced s.P (slice (inverse s T) μ) := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  obtain ⟨e,he,hi,_⟩ := h.finite_homeo hT
  apply per_charge (j := fun μ => evolve s μ T) (flow_deck hT) _ he hi
  intro z
  refine ⟨rfl,?_⟩
  ext i
  simp [flow,position]

theorem reversible (hi : Uniqueness.Terminal r.o) :
    (∃ e : Phase s.P ≃ₜ Phase s.P, (e : Phase s.P → Phase s.P) = fullMap s.P (finish s) ∧
      (e.symm : Phase s.P → Phase s.P) = fullMap s.P (back s) ∧
      TendstoLocallyUniformly (fun T => fullMap s.P (inverse s T)) e.symm atTop) ∧
    ∀ μ, ∃ f : Cylinder s.P ≃ₜ Cylinder s.P,
      (f : Cylinder s.P → Cylinder s.P) = reduced s.P (endPlane s μ) ∧
      (f.symm : Cylinder s.P → Cylinder s.P) = reduced s.P (slice (back s) μ) ∧
      TendstoLocallyUniformly (fun T => reduced s.P (slice (inverse s T) μ)) f.symm atTop := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  obtain ⟨l,hl⟩ := hi.light
  have hw : Optical.Travel r.o l := ⟨h.zero,hl⟩
  obtain ⟨e,he,hb⟩ := (homeo h hw hi.faithful).1
  have ha := backward h hw hi.faithful
  refine ⟨⟨e,he,hb,by rw [hb]; exact ha⟩,fun μ => ?_⟩
  obtain ⟨f,hf,hg⟩ := h.homeomorphism hw hi.faithful
  obtain ⟨v,hv,hj⟩ := per_charge (h.finish_deck hw) (h.coordinates hw) hf hg μ
  refine ⟨v,hv,hj,?_⟩
  rw [hj]
  have hd := (h.finish_deck hw).inverse (hf ▸ f.bijective)
  apply slice_convergence _ hd ha μ
  filter_upwards [eventually_ge_atTop s.A] with T hT
  obtain ⟨d,hm,_⟩ := h.finite_homeo hT
  exact (flow_deck hT).inverse (hm ▸ d.bijective)

theorem homeomorphisms (hb : BoundedSpeed s) :
    (∃ e : Phase s.P ≃ₜ Phase s.P, (e : Phase s.P → Phase s.P) = fullMap s.P (finish s) ∧
      TendstoLocallyUniformly (fun T => fullMap s.P (inverse s T)) e.symm atTop) ∧
    ∀ μ, ∃ f : Cylinder s.P ≃ₜ Cylinder s.P,
      (f : Cylinder s.P → Cylinder s.P) = reduced s.P (endPlane s μ) ∧
      TendstoLocallyUniformly (fun T => reduced s.P (slice (inverse s T) μ)) f.symm atTop := by
  obtain ⟨⟨e,he,_,hi⟩,hv⟩ := reversible h (reconstruct h hb)
  refine ⟨⟨e,he,hi⟩,fun μ => ?_⟩
  obtain ⟨f,hf,_,hg⟩ := hv μ
  exact ⟨f,hf,hg⟩

end
end Tidal.Periods
