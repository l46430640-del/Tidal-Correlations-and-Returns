import Tidal.Science.Background

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! Transport independence of two scalar curvature invariants from
the radial parameter to the physical chart (T,x). -/

open Rigidity

section Transport
variable {F H : Base → Base} {U V : Set Base}

theorem reparametrize (hU : IsOpen U) (hV : IsOpen V)
    (hf : MapsTo F U V) (hg : MapsTo H V U)
    (hl : LeftInvOn H F U) (hr : RightInvOn H F V)
    (hdf : ∀ x ∈ U, DifferentiableAt ℝ F x) (hdg : ∀ y ∈ V, DifferentiableAt ℝ H y)
    {p q : FieldOn} (h : Rank U p q) : Rank V (p ∘ H) (q ∘ H) := by
  obtain ⟨A,ha,ho,hc,hi⟩ := h
  refine ⟨V ∩ H ⁻¹' A,inter_subset_left,isOpen_iff_mem_nhds.mpr fun y hy =>
    inter_mem (hV.mem_nhds hy.1) ((hdg y hy.1).continuousAt (ho.mem_nhds hy.2)),?_,?_⟩
  · intro y hy
    rw [mem_closure_iff_frequently]
    have ht := (hdf _ (hg hy)).continuousAt.tendsto
    rw [hr hy] at ht
    have hs := mem_closure_iff_frequently.mp (hc (hg hy))
    intro hn
    apply hs
    filter_upwards [ht.eventually hn] with x hn hx
    exact hn ⟨hf (ha hx),show H (F x) ∈ A from (hl (ha hx)).symm ▸ hx⟩
  rintro y ⟨hy,ha'⟩
  let x := H y
  have hx : x ∈ U := hg hy
  have hl' : H ∘ F =ᶠ[𝓝 x] id := by
    filter_upwards [hU.mem_nhds hx] with z hz using hl hz
  have hd (f : FieldOn) (hn : fderiv ℝ f x ≠ 0) :
      (fderiv ℝ (f ∘ H) y).comp (fderiv ℝ F x) = fderiv ℝ f x := by
    have h' : DifferentiableAt ℝ f (H y) :=
      by_contra fun he => hn (fderiv_zero_of_not_differentiableAt he)
    have hc : DifferentiableAt ℝ (f ∘ H) (F x) := by rw [show F x = y from hr hy]; exact h'.comp y (hdg y hy)
    have hcomp : (f ∘ H) ∘ F =ᶠ[𝓝 x] f := hl'.mono fun _ he => congrArg f he
    have e := fderiv_comp x hc (hdf x hx)
    rw [show F x = y from hr hy,hcomp.fderiv_eq] at e
    exact e.symm
  apply LinearIndependent.of_comp
    (((ContinuousLinearMap.compL ℝ Base Base ℝ).flip (fderiv ℝ F x)).toLinearMap)
  have hh := hi x ha'
  convert hh using 1 <;> try rfl
  funext i
  fin_cases i
  · exact hd _ (hh.ne_zero 0)
  exact hd _ (hh.ne_zero 1)

end Transport

open Causal
variable {o : Orbit}

def inArea (o : Orbit) (x : Base) : Base := (o.T x.1,x.2)
def inRadial (o : Orbit) (x : Base) : Base := (parameter o x.1,x.2)
def chart (o : Orbit) (U : Set Base) :=
  {y : Base | o.T o.a < y.1} ∩ inRadial o ⁻¹' U

theorem dparameter {t : ℝ} (ht : o.T o.a < t) :
    HasDerivAt (parameter o) (o.n (parameter o t))⁻¹ t := by
  have hi := parameter_mem o t
  exact HasDerivAt.of_local_left_inverse (parameter_cont o).continuousAt (o.dT hi)
    (o.npos hi).ne' ((eventually_gt_nhds ht).mono fun _ h => parameter_eq h.le)

theorem chart_open {U : Set Base} (ho : IsOpen U) : IsOpen (chart o U) :=
  (isOpen_lt continuous_const continuous_fst).inter
    (ho.preimage (((parameter_cont o).comp continuous_fst).prodMk continuous_snd))

theorem later {y : Base} (hy : o.T o.a < y.1) : inRadial o y ∈ active o := by
  apply (o.T_strict.lt_iff_lt (mem_Ici.mpr le_rfl) (mem_Ici.mpr (parameter_mem _ _))).mp
  rwa [parameter_eq hy.le]

theorem radial_area {x : Base} (hx : x ∈ active o) : inRadial o (inArea o x) = x := by
  have ht : o.a ≤ x.1 := le_of_lt hx
  exact Prod.ext (o.T_strict.injOn (parameter_mem _ _) ht
    (parameter_eq (o.T_le le_rfl ht))) rfl

theorem area_rank {U : Set Base} {p q : FieldOn} (hu : U ⊆ active o) (ho : IsOpen U)
    (h : Rank U p q) : Rank (chart o U) (p ∘ inRadial o) (q ∘ inRadial o) := by
  refine reparametrize (F := inArea o) ho (chart_open ho) ?_ (fun _ hy => hy.2)
    (fun _ hx => radial_area (hu hx)) ?_ ?_ ?_ h
  · intro x hx
    have ht : o.a < x.1 := hu hx
    exact ⟨o.T_strict (mem_Ici.mpr le_rfl) ht.le ht,
      show inRadial o (inArea o x) ∈ U by rwa [radial_area (hu hx)]⟩
  · exact fun y hy => Prod.ext (parameter_eq (le_of_lt hy.1)) rfl
  · intro x hx
    exact (((o.dT (le_of_lt (hu hx))).differentiableAt).comp x differentiableAt_fst).prodMk
      differentiableAt_snd
  exact fun x hx => ((dparameter hx.1).differentiableAt.comp x differentiableAt_fst).prodMk
    differentiableAt_snd

end
end Tidal.Letter
