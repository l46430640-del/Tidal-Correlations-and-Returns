import Tidal.Island.Reading

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Island
noncomputable section
open scoped NNReal

open Real LocalWave Weaver Quadrature
open scoped ContDiff ENat
variable {A B x y z t v C ρ P : ℝ} {W : Wave} {J K : Set ℝ}
  {g : World} {a : ℝ → ℝ} {u b : Values} {p : Point}
open Endpoint Strip

def parameter (g : World) (x : ℝ) :=
  (limUnder (approaching x) (Function.uncurry (reading g))).1 0 / 2

structure Terminal (g : World) (x : ℝ) : Prop where
  ordered : 1 < parameter g x
  regular : ContinuousAt (parameter g) x
  tends : Tendsto (Function.uncurry (reading g)) (approaching x) (𝓝 (settled (2*parameter g x)))

theorem refuge (hg : Solution P g) (h : Mosaic.Refuge A J g x) :
    Terminal g x ∧ parameter g x ∈ J := by
  obtain ⟨z,ρ,C,W,hm,hs,h₀⟩ := h
  have hz : Zone g A x z ρ C J W := ⟨hm,hs,h₀⟩
  obtain ⟨q,N,b₀,hq,hj⟩ := hm.final
  have hc := hm.positive
  have hh : |x-x| < C*exp (-A) := by rw [sub_self,abs_zero]; positivity
  have hi := abs_le.mp (hz.inside (y := x) (by rw [sub_self,abs_zero]; positivity))
  have he : parameter g =ᶠ[𝓝 x] (fun y => q (y-z)) := by
    filter_upwards [((continuous_id'.sub continuous_const).abs.continuousAt).eventually
      (gt_mem_nhds hh)] with y hy
    rw [parameter,(hz.near hg hy hq).limUnder_eq]
    simp [settled,rest]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [he.self_of_nhds]; exact hq.ordered _ hi
  · exact ((hq.parameter _ hi).comp (f := fun y => y-z)
      (continuous_id'.sub continuous_const).continuousAt).congr_of_eventuallyEq he
  · rw [he.self_of_nhds]; exact hz.near hg hh hq
  rw [he.self_of_nhds]; exact hj _ hi

def Ends (g : World) (K : Set ℝ) := ∀ x ∈ K, Terminal g x

namespace Ends
variable (h : Ends g K)
include h

theorem uniform {E : Type*} [MetricSpace E] (hk : IsCompact K) (f : Probe → E)
    (hf : ∀ q, 1 < q → ContinuousAt f (settled (2*q))) :
    TendstoUniformlyOn (fun t x => f (reading g t x))
      (fun x => f (settled (2*parameter g x))) atTop K := by
  apply uniform_limit hk
  · intro x hx
    exact (hf _ (h _ hx).ordered).tendsto.comp (settled_continuous.continuousAt.tendsto.comp
      ((h _ hx).regular.tendsto.const_mul _))
  exact fun x hx => (hf _ (h _ hx).ordered).tendsto.comp (h _ hx).tends

theorem nonflat (hk : IsCompact K) :
    ∀ᶠ t in atTop, ∀ x ∈ K, Matrix.trace (tidal (reading g t x)^2) ≠ 0 := by
  apply (eventually_prod_principal_iff (p := fun z : ℝ × ℝ =>
    Matrix.trace (tidal (reading g z.1 z.2)^2) ≠ 0)).mp
  apply Filter.Eventually.filter_mono (Filter.prod_mono le_rfl principal_le_nhdsSet)
  apply hk.mem_prod_nhdsSet_of_forall
  intro x hx
  exact (((tidal_continuous.pow 2).matrix_trace.continuousAt.tendsto).comp
    (h x hx).tends).eventually (eventually_ne_nhds (nonzero (h _ hx).ordered))

end Ends

open scoped Matrix.Norms.Frobenius

/-- Uniform limits on any compact part of the terminal region, even
when its pieces came from different times and different models. -/
structure Kasner (g : World) (K : Set ℝ) : Prop where
  terminal : Ends g K
  expansion_limit : TendstoUniformlyOn (fun t x => expansion (reading g t x))
    (fun x => exponents (parameter g x)) atTop K
  full_limit : TendstoUniformlyOn (fun t x => tidal (reading g t x))
    (fun x => diagonal (parameter g x)) atTop K
  positive : ∀ x ∈ K, 0 < √(8*Ranks.Kasner (parameter g x)/27)
  electric_limit : TendstoUniformlyOn (fun t x => electric (reading g t x))
    (fun x => √(8*Ranks.Kasner (parameter g x)/27)) atTop K
  magnetic_limit : TendstoUniformlyOn (fun t x => magnetic (reading g t x))
    (fun _ => 0) atTop K
  defined : ∀ᶠ t in atTop, ∀ x ∈ K, Matrix.trace (tidal (reading g t x)^2) ≠ 0
  speciality : TendstoUniformlyOn (fun t x => index (reading g t x))
    (fun x => (Ranks.Kasner (parameter g x):ℂ)) atTop K

theorem Ends.kasner (h : Ends g K) (hk : IsCompact K) : Kasner g K := by
  have hp x hx := one_pos.trans (h x hx).ordered
  refine ⟨h,?_,?_,?_,?_,?_,h.nonflat hk,?_⟩
  · simpa only [exponents_eq] using! h.uniform hk expansion fun _ _ => expansion_continuous.continuousAt
  · simpa only [diagonal_eq] using! h.uniform hk tidal fun _ _ => tidal_continuous.continuousAt
  · intro x hx
    have ht := (shape (h x hx).ordered).1
    positivity
  · exact (h.uniform hk electric fun _ _ => electric_continuous.continuousAt).congr_right
      fun x hx => electric_eq (hp x hx)
  · simpa only [magnetic_eq] using! h.uniform hk magnetic fun _ _ => magnetic_continuous.continuousAt
  · exact (h.uniform hk index fun _ hq => index_continuous (nonzero hq)).congr_right
      fun x hx => index_eq (hp x hx)

end
end Tidal.Island
