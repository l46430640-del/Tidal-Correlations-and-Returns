import Tidal.Strip.Directional

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ} {df dg : α × ℝ → X → ℂ}
open Disk Jets

theorem unchanged {S : Set ℝ} {a b : ℝ} {u : ℝ → ℂ}
    (hS : OrdConnected S) (ha : a ∈ S) (hb : b ∈ S)
    (h : ∀ t ∈ S, HasDerivWithinAt u 0 S t) : u b = u a := by
  have he := (convex_iff_ordConnected.mpr hS).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:ℂ)) h (fun _ _ => (norm_zero (E := ℂ)).le) ha hb
  rw [zero_mul] at he
  exact sub_eq_zero.mp (norm_le_zero_iff.mp he)

theorem fundamental {S : Set ℝ} {a : ℝ} {u v : ℝ → ℂ}
    (I : Segment S) (ha : a ∈ S) (hv : ContinuousOn v S)
    (h : ∀ t ∈ S, HasDerivWithinAt u (v t) S t) :
    u a = u I.a + ∫ t in I.a..a, v t := by
  have he := unchanged (u := fun b => u b - ∫ t in I.a..b, v t) I.connected I.first.1 ha
    (fun t ht => by
      have hd := (h t ht).sub (I.deriv hv ht)
      rw [sub_self] at hd
      exact hd)
  simp only [intervalIntegral.integral_same,sub_zero] at he
  exact sub_eq_iff_eq_add.mp he

variable [FiniteDimensional ℂ X]

theorem mixed {S : Set ℝ} {U : Set X} {u v : ℝ → X → ℂ} {a : ℝ} {x : X}
    (I : Segment S) (ho : IsOpen U) (ha : a ∈ S) (hx : x ∈ U)
    (hf : DifferentiableAt ℂ (u I.a) x)
    (hv : ContinuousOn (Function.uncurry v) (S ×ˢ U))
    (hd : ∀ t ∈ S, ∀ y ∈ U, DifferentiableAt ℂ (v t) y)
    (he : ContinuousOn (fun t => D e (v t) x) S)
    (h : ∀ t ∈ S, ∀ y ∈ U, HasDerivWithinAt (fun s => u s y) (v t y) S t) :
    HasDerivWithinAt (fun t => D e (u t) x) (D e (v a) x) S a := by
  have heq (t : ℝ) (ht : t ∈ S) :
      D e (u t) x = D e (u I.a) x + ∫ s in I.a..t, D e (v s) x := by
    have hr : u t =ᶠ[𝓝 x] (fun y => u I.a y + ∫ s in I.a..t, v s y) := by
      filter_upwards [ho.eventually_mem hx] with y hy
      exact fundamental I ht (hv.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ hs => ⟨hs,hy⟩)) (fun s hs => h s hs y hy)
    obtain ⟨hD,hI⟩ := deriv_integral I.closed ho (I.first.2 ht)
      (I.connected.out I.first.1 ht) hv hd hx
    have hm := (hf.hasFDerivAt.add hD).congr_of_eventuallyEq hr
    let E := ContinuousLinearMap.apply ℂ ℂ e
    unfold D
    rw [hm.fderiv,add_apply]
    exact congrArg (_ + ·) (E.intervalIntegral_comp_comm hI).symm
  exact ((I.deriv he ha).const_add (D e (u I.a) x)).congr heq (heq _ ha)

theorem Time.spatial (ht : Time B f g) (hf : Regular B R f) (hg : Regular B R g)
    (he : e ∈ R) : Time B (fun z => D e (f z)) (fun z => D e (g z)) := by
  have h := Filter.Eventually.and hf (Filter.Eventually.and hg
    (Filter.Eventually.and (hg.spatial he) ht))
  obtain ⟨k,hk⟩ := Scale.uniform.mp h
  refine Scale.uniform.mpr ⟨k,during.mpr ?_⟩
  filter_upwards [during.mp hk,B.intervals] with i hi hs
  let I := hs.some
  let U := ball (0:X) (B.base.size k i)
  have hz {a : ℝ} (ha : a ∈ B.times i) {y : X} (hy : y ∈ U) :=
    hi a ha y (mem_ball_zero_iff.mp hy)
  intro t ht' x hx
  have hx' : x ∈ U := mem_ball_zero_iff.mpr hx
  apply mixed (u := fun s => f (i,s)) (v := fun s => g (i,s)) I isOpen_ball ht' hx'
    (hz I.first.1 hx').1.diff
  · exact fun _ h' => (hz h'.1 h'.2).2.1.joint.mono (prod_mono Subset.rfl (subset_univ _))
  · exact fun _ ha _ hy => (hz ha hy).2.1.diff
  · have hc : ContinuousOn (Function.uncurry (fun s => D e (g (i,s)))) (B.times i ×ˢ U) :=
      fun _ h' => (hz h'.1 h'.2).2.2.1.joint.mono (prod_mono Subset.rfl (subset_univ _))
    exact hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ha => ⟨ha,hx'⟩)
  · exact fun _ ha _ hy => (hz ha hy).2.2.2

end
end Tidal.Strip
