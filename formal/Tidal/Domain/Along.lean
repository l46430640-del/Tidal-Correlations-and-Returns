import Tidal.Domain.Inverse

open Set Filter Topology Real
namespace Tidal.Domain
noncomputable section
open Turn Tidal.Frame Tidal.Data
open scoped Classical ContDiff

/-! The projected world lines used to count the crossings are
in the two disjoint causal futures of the global solution. -/

variable {A t x c v : ℝ} {o : Orbit} {z : Solution A} {θ : ℝ → ℝ}

theorem lift (ht : o.a ≤ t) (hv : |v| ≤ o.R t) (x c : ℝ) :
    ∃ d : Frame.Vector, d.o = 1 ∧ d.b = v * (o.n t)⁻¹ ∧
      normSq (o.T t) (radial o c (t,x)) d ≤ 0 := by
  let d : Frame.Vector := ⟨o.n t,-(A₁ o c t x*v),-(A₂ o t*v),v⟩
  refine ⟨scale (o.n t)⁻¹ d,mul_inv_cancel₀ (o.npos ht).ne',rfl,?_⟩
  rw [norm_scale]
  apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  rw [normSq,o.area_eq ht,in_frame ht _ _ _ (show d.o = o.n t from rfl)]
  simp only [Frame.inner,values,inLambda,d,neg_add_cancel,mul_zero,add_zero,mul_one,← light]
  have h : v^2 ≤ o.R t^2 := sq_le_sq.mpr (hv.trans (le_abs_self _))
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (Frame.base o t x))]

theorem follows (ht : o.a ≤ t) (hv : CausalOn o θ o.a t)
    (ha : ∀ s ∈ Icc o.a t, z.field (o.T s,θ s) = radial o c (s,θ s)) :
    connected z (o.T o.a,θ o.a) (o.T t,θ t) := by
  obtain ⟨f,hf⟩ := invertible o
  have he := (hf _ le_rfl).1
  have he' := (hf _ ht).1
  apply Relation.ReflTransGen.single
  refine ⟨o.T_le le_rfl ht,θ ∘ f,?_,by simp [he],by simp [he']⟩
  intro T hT
  obtain ⟨s,hs,rfl⟩ := covers o hT.1
  have hst : s ∈ Icc o.a t := ⟨hs,(o.T_strict.le_iff_le hs ht).mp hT.2⟩
  obtain ⟨v,hd,hv'⟩ := hv _ hst
  obtain ⟨d,h₀,hb,hn⟩ := lift hs hv' (θ s) c
  obtain ⟨h₁,h₂⟩ := hf s hs
  rw [Function.comp_apply,h₁,ha s hst]
  exact ⟨d,h₀,hb.symm ▸ (show HasDerivAt θ v (f (o.T s)) by rwa [h₁]).comp _ h₂,hn⟩

def patch (z : Solution A) (o : Orbit) (c : ℝ) (θ : ℝ → ℝ) :=
  ∀ t ≥ o.a, ∀ᶠ p : ℝ × ℝ in 𝓝 (t,θ t), o.a ≤ p.1 →
    z.field (o.T p.1,p.2) = radial o c p

theorem patch.at_point (h : patch z o c θ) (ht : o.a ≤ t) :
    z.field (o.T t,θ t) = radial o c (t,θ t) :=
  (h t ht).self_of_nhds ht

theorem local_copy {β r : ℝ}
    (h : ∀ t ≥ o.a, strip o β r t (θ t))
    (he : ∀ s ≥ o.a, ∀ y, strip o β r s y → z.field (o.T s,y) = radial o c (s,y)) :
    patch z o c θ := by
  intro t ht
  have hu : ContinuousAt (fun p : ℝ × ℝ => 2*r+budget o o.a-budget o p.1) (t,θ t) :=
    continuousAt_const.sub (show ContinuousAt (budget o ∘ Prod.fst) (t,θ t) from
      (dbudget ht).continuousAt.comp continuousAt_fst)
  have hv : ContinuousAt (fun p : ℝ × ℝ => β*sin p.2) (t,θ t) := by fun_prop
  filter_upwards [hu.eventually_lt hv (h t ht)] with p hp hs using he _ hs _ hp

end
end Tidal.Domain
