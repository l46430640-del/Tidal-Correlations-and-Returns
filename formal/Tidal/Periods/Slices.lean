import Tidal.Periods.Speed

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

theorem slice_proj [Fact (0 < P)] {M : Space → Space} (hd : DeckMap P M)
    (μ : Plane) (q : Cylinder P) :
    reduced P (slice M μ) q = (fullMap P M ((μ,q),0)).1.2 := by
  obtain ⟨v,rfl⟩ := (cylinder P).onto q
  have he : ((μ,plane P v),0) = mark P ((μ,v),0) := by simp [mark,orbit]; rfl
  rw [he,fullMap,(full P).commutes (respects hd),
    reduced,(cylinder P).commutes (on_plane (deck_slice hd μ))]
  rfl

theorem slice_convergence [Fact (0 < P)] {M : ℝ → Space → Space} {N : Space → Space}
    (hm : ∀ᶠ T in atTop, DeckMap P (M T)) (hn : DeckMap P N)
    (he : TendstoLocallyUniformly (fun T => fullMap P (M T)) (fullMap P N) atTop)
    (μ : Plane) :
    TendstoLocallyUniformly (fun T => reduced P (slice (M T) μ)) (reduced P (slice N μ))
      atTop := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  have hi := tendstoLocallyUniformly_iff_forall_isCompact.mp he _
    (hK.image (show Continuous (fun q : Cylinder P => ((μ,q),(0:Fiber))) by fun_prop))
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hm,Metric.tendstoUniformlyOn_iff.mp hi ε hε] with T ht hT y hy
  have hv := hT ((μ,y),0) ⟨y,hy,rfl⟩
  rw [slice_proj hn,slice_proj ht]
  rw [Prod.dist_eq,max_lt_iff,Prod.dist_eq,max_lt_iff] at hv
  exact hv.1.2

theorem per_charge [Fact (0 < P)] {M N : Space → Space} {j : Plane → Plane → Plane}
    (hd : DeckMap P M) (he : ∀ z, (M z).1 = (z.1.1,j z.1.1 z.1.2) ∧
      (M z).2 = z.2+(M (z.1,0)).2)
    {e : Space ≃ₜ Space} (hm : (e : Space → Space) = M) (hn : (e.symm : Space → Space) = N)
    (μ : Plane) :
    ∃ f : Cylinder P ≃ₜ Cylinder P, (f : Cylinder P → Cylinder P) = reduced P (j μ) ∧
      (f.symm : Cylinder P → Cylinder P) = reduced P (slice N μ) := by
  have hj : slice M μ = j μ := by
    funext q
    rw [slice,(he _).1]
  obtain ⟨v,hv,hw⟩ := slice_homeo he hm μ
  have ht := deck_slice hd μ
  rw [hj] at ht
  obtain ⟨f,hf,hi⟩ := (cylinder P).homeomorphism (on_plane ht) hv
  rw [hw,hn] at hi
  exact ⟨f,hf,hi⟩

end
end Tidal.Periods
