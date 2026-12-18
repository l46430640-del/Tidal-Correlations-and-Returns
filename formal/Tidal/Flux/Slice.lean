import Tidal.Flux.Hitting

open Set Filter Topology Real
namespace Tidal.Flux
noncomputable section
open Turn State MeasureTheory

/-! Conversely, a positive part of a transverse section sweeps out
positive volume. This direction is needed at a fixed initial area. -/

open Metric

theorem spread {f : State → State} {D : Tangent} {x : State}
    (hd : HasStrictFDerivAt f D x) (hn : D.det ≠ 0) :
    ∃ U ∈ 𝓝 x, ∀ E ⊆ U, volume (f '' E) = 0 → volume E = 0 := by
  have hz : 0 < ENNReal.ofReal |D.det| := ENNReal.ofReal_pos.mpr (abs_pos.mpr hn)
  obtain ⟨m,hm,hv⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hz
  obtain ⟨δ,h,hδ⟩ :=
    ((mul_le_addHaar_image_of_lt_det volume D hv).and (eventually_mem_nhdsWithin)).exists
  obtain ⟨U,hU,hu⟩ := hd.approximates_deriv_on_nhds (Or.inr (show 0 < δ from hδ))
  refine ⟨U,hU,?_⟩
  intro E he h0
  exact (mul_eq_zero.mp (le_zero_iff.mp ((h E f (hu.mono_set he)).trans_eq h0))).resolve_left hm.ne'

theorem fill_erase (i : Fin 5) (c : ℝ) (x : State) :
    fill i c (erase i x) = Function.update x i c := by
  apply (split i).injective
  rw [← fill_eq,(split i).apply_symm_apply,split_eq]
  simp
  ext j
  exact (Function.update_of_ne (i.succAbove_ne j) ..).symm

theorem split_fill (i : Fin 5) (c : ℝ) (u : Screen) : split i (fill i c u) = (c,u) := by
  rw [← fill_eq,(split i).apply_symm_apply]

theorem fill_cont (i : Fin 5) : Continuous (fun z : ℝ × Screen => fill i z.1 z.2) := by
  apply continuous_pi
  intro j
  cases j using Fin.succAboveCases i with
  | x => simp [fill]; exact continuous_fst
  | p j => simp [fill]; fun_prop

def project (i : Fin 5) : Tangent :=
  ContinuousLinearMap.pi (fun j => if j = i then 0 else ContinuousLinearMap.proj j)

theorem project_eq (i : Fin 5) (x : State) : project i x = Function.update x i 0 := by
  ext j
  by_cases h : j = i <;> simp [project,h]

theorem dproject (i : Fin 5) (c : ℝ) (x : State) :
    HasStrictFDerivAt (fun z => Function.update z i c) (project i) x := by
  apply hasStrictFDerivAt_pi.mpr
  intro j
  rcases eq_or_ne j i with rfl|h
  · simp
    exact hasStrictFDerivAt_const c x
  · simp [h]
    exact hasStrictFDerivAt_apply j x

theorem sweep {i : Fin 5} {c : ℝ} {u : Screen} (h : field (fill i c u) i ≠ 0) :
    ∃ (f : State → State) (U : Set State), U ∈ 𝓝 (fill i 0 u) ∧
      (∀ x ∈ U, 0 < x i → f x = flow (x i) (fill i c (erase i x))) ∧
      ∀ E ⊆ U, volume (f '' E) = 0 → volume E = 0 := by
  let y := fill i c u
  let x := fill i 0 u
  let Z := fun z : State => (Function.update z i c,z i)
  have he : Z x = (y,0) := by
    have hx := split_fill i 0 u
    rw [split_eq] at hx
    unfold Z x y
    rw [← fill_erase,(Prod.mk.inj hx).1,(Prod.mk.inj hx).2]
  have hz : HasStrictFDerivAt Z ((project i).prod (ContinuousLinearMap.proj i)) x :=
    (dproject i c x).prodMk (hasStrictFDerivAt_apply i x)
  obtain ⟨r,hr,ε,hε,α,J,hα,hJ⟩ := lifted smooth y 0
  have hy : y ∈ ball y r := mem_ball_self hr
  have hd := hJ (y,0) ⟨hy,by constructor <;> linarith⟩
  rw [(hα y hy).1,(hα y hy).2.1] at hd
  rw [← he] at hd
  let D : Tangent := ((ContinuousLinearMap.id ℝ State).coprod
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (field y))).comp
    ((project i).prod (ContinuousLinearMap.proj i))
  have hn : D.det ≠ 0 := by
    apply IsUnit.ne_zero
    apply (LinearMap.isUnit_iff_isUnit_det D.toLinearMap).mp
    rw [LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot']
    intro z hz
    change project i z + z i • field y = 0 at hz
    rw [project_eq] at hz
    have hv := congrFun hz i
    simp only [Pi.add_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,Function.update_self,zero_add] at hv
    have hi := (mul_eq_zero.mp hv).resolve_right h
    rw [hi,zero_smul,add_zero,← hi,Function.update_eq_self] at hz
    exact hz
  obtain ⟨U,hU,hu⟩ := spread (hd.comp _ hz) hn
  let V := ball y r ×ˢ Ioo (0-ε) (0+ε)
  have hv : Z ⁻¹' V ∈ 𝓝 x := hz.continuousAt.preimage_mem_nhds
    (by rw [he]; exact (isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hy,by constructor <;> linarith⟩)
  refine ⟨fun z => α (Z z),U ∩ Z ⁻¹' V,inter_mem hU hv,?_,fun _ hE => hu _ (hE.trans inter_subset_left)⟩
  rintro z ⟨_,hz⟩ ht
  have hz' : Z z ∈ V := hz
  have hh : ODE.Arc field (Z z).1 (z i) (fun s => α ((Z z).1,s)) := by
    refine ⟨(hα _ hz'.1).1,?_⟩
    intro s hs
    exact ((hα _ hz'.1).2.2 s ⟨by linarith [hs.1],hs.2.trans_lt hz'.2.2⟩).1
  rw [fill_erase]
  exact hh.unique (arc _ _) smooth (right_mem_Icc.mpr ht.le)

/-- A full-measure conclusion about forward tails is available from
almost every transverse point of any fixed section. The good state
can be chosen arbitrarily close in positive time. -/
theorem slice {P : State → Prop} (i : Fin 5) (c : ℝ) (hp : ∀ᵐ x ∂volume, P x)
    {b : ℝ} (hb : 0 < b) :
    ∀ᵐ u ∂volume, field (fill i c u) i ≠ 0 → ∃ t ∈ Ioo 0 b, P (flow t (fill i c u)) := by
  rw [ae_iff]
  let A := {u | ¬ (field (fill i c u) i ≠ 0 → ∃ t ∈ Ioo 0 b, P (flow t (fill i c u)))}
  apply measure_null_of_locally_null A
  intro u hu
  have hi : field (fill i c u) i ≠ 0 := Classical.not_imp.mp hu |>.1
  obtain ⟨f,U,hU,he,hs⟩ := sweep hi
  have hv : (fun z : ℝ × Screen => fill i z.1 z.2) ⁻¹' U ∈ 𝓝 ((0:ℝ),u) :=
    (fill_cont i).continuousAt.preimage_mem_nhds hU
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp hv
  let V := A ∩ ball u r
  let D := Ioo 0 (min b r)
  let E := split i ⁻¹' (D ×ˢ V)
  have hE : E ⊆ U := by
    intro z hz
    change split i z ∈ D ×ˢ V at hz
    have ht : (split i z).1 ∈ Ioo 0 (min b r) := hz.1
    have hk : split i z ∈ ball ((0:ℝ),u) r := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨by simpa [Real.dist_eq,abs_of_pos ht.1] using ht.2.trans_le (min_le_right b r),hz.2.2⟩
    have hf : fill i (split i z).1 (split i z).2 ∈ U := hh hk
    rwa [← fill_eq,Prod.mk.eta,(split i).symm_apply_apply] at hf
  have hZ : volume E = 0 := by
    apply hs E hE
    apply measure_mono_null _ (ae_iff.mp hp)
    rintro _ ⟨z,hz,rfl⟩
    have ht : z i ∈ Ioo 0 (min b r) := hz.1
    have ha : erase i z ∈ A := hz.2.1
    change ¬ P (f z)
    rw [he z (hE hz) ht.1]
    exact fun hh => ha (fun _ => ⟨z i,⟨ht.1,ht.2.trans_le (min_le_left ..)⟩,hh⟩)
  unfold E at hZ
  rw [(split_preserves i).measure_preimage_equiv] at hZ
  change ((volume : Measure ℝ).prod volume) (D ×ˢ V) = 0 at hZ
  rw [Measure.prod_prod] at hZ
  have hd : 0 < volume D := by
    rw [show D = Ioo 0 (min b r) by rfl,Real.volume_Ioo,sub_zero]
    exact ENNReal.ofReal_pos.mpr (lt_min hb hr)
  exact ⟨V,inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)),
    (mul_eq_zero.mp hZ).resolve_left hd.ne'⟩

end
end Tidal.Flux
