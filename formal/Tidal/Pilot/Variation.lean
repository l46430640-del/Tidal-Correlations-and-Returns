import Tidal.Pilot.Trace

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Pilot
noncomputable section
open scoped NNReal

open Real Weaver Quadrature
open scoped ContDiff ENat
variable {A B P t s x ρ r C κ c θ : ℝ} {p : Point} {g : World} {F G : Scalar}
variable {m : Charge}
variable {h : Form} {p₀ : Plane} {γ : ℝ → Plane} {f : ℝ → ℝ} {u v b : ℝ}
open Form Liouville
namespace System
variable (d : System P) {y z : Phase} {α β : ℝ → Phase} {p₁ : Plane}
variable {J : ℝ → Tangent}

def Regular (y : Phase) (t : ℝ) :=
  ∃ D : Vertical, HasFDerivAt (d.step y.1 t) D y.2 ∧ D.det = 1

theorem stationary (hd : HasDerivAt J ((fderiv ℝ d.form.field y).comp (J t)) t)
    (hv : ∀ v, (J t (vertical v)).1 = 0) :
    HasDerivAt (fun s => (Pilot.block (J s)).det) 0 t := by
  let D := fderiv ℝ d.form.field y
  have he : Pilot.block (D.comp (J t)) = (Pilot.block D).comp (Pilot.block (J t)) := by
    ext v i
    change (D (J t (vertical v))).2 i = (D (0,(J t (vertical v)).2)).2 i
    rw [← hv v]
  have hh : HasDerivAt (fun u => mat (Pilot.block (J u)))
      (mat (Pilot.block D) * mat (Pilot.block (J t))) t := by
    rw [← mat_comp,← he]
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    have hj := hd.clm_apply (hasDerivAt_const t (vertical (Pi.single j (1 : ℝ))))
    simp only [ContinuousLinearMap.map_zero,add_zero] at hj
    exact hasDerivAt_pi.mp (forget.hasFDerivAt.comp_hasDerivAt t hj) i
  simpa only [mat_det,D,Pilot.divergence d.valid,zero_mul] using
    BianchiIX.hasDerivAt_matrix_det_of_mul hh

theorem tangent {D : Tangent} (ht : 0 ≤ t) (hd : HasFDerivAt (d.flow t) D y) :
    (∀ v, (D (vertical v)).1 = 0) ∧ HasFDerivAt (d.step y.1 t) (Pilot.block D) y.2 := by
  have hg := hd.comp y.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) y.1 y.2)
  have he : (fun z : Plane => (d.flow t (y.1,z)).1) = fun _ => y.1+t :=
    funext fun z => d.proj _ ht
  have hh := (ContinuousLinearMap.fst ℝ ℝ Plane).hasFDerivAt.comp y.2 hg
  have hc : HasFDerivAt (fun z : Plane => (d.flow t (y.1,z)).1) (0 : Plane →L[ℝ] ℝ) y.2 :=
    he.symm ▸ (hasFDerivAt_const _ _)
  exact ⟨fun v => DFunLike.congr_fun (hh.unique hc) v,forget.hasFDerivAt.comp y.2 hg⟩

theorem local_step (p : Phase) :
    ∃ r > (0:ℝ), ∃ ε > (0:ℝ), ∀ y ∈ ball p r, ∀ s ∈ Ico 0 ε, d.Regular y s := by
  obtain ⟨r,hr,ε,hε,α,J,hα,hJ⟩ := Flux.lifted (smooth (k := 2) d.valid) p 0
  refine ⟨r,hr,ε,hε,?_⟩
  intro y hy t ht
  have hs (s : ℝ) (hu : s ∈ Icc 0 t) : s ∈ Ioo (0-ε) (0+ε) :=
    ⟨by linarith [hu.1],by linarith [hu.2,ht.2]⟩
  have hD (s : ℝ) (hu : s ∈ Icc 0 t) : HasFDerivAt (d.flow s) (J (y,s)) y := by
    have he : (fun z => α (z,s)) =ᶠ[𝓝 y] d.flow s := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      have ha : ODE.Arc d.form.field z s (fun u => α (z,u)) :=
        ⟨(hα z hz).1,fun u hh => ((hα z hz).2.2 u (hs u (Icc_subset_Icc_right hu.2 hh))).1⟩
      exact ha.unique (d.arc ..) (smooth (k := 1) d.valid) (right_mem_Icc.mpr hu.1)
    have hd := (hJ (y,s) ⟨hy,hs s hu⟩).hasFDerivAt.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y s)
    apply HasFDerivAt.congr_of_eventuallyEq _ he.symm
    convert! hd using 1
    ext z <;> simp
  have hd (s : ℝ) (hu : s ∈ Icc 0 t) :
      HasDerivAt (fun u => (Pilot.block (J (y,u))).det) 0 s :=
    d.stationary ((hα y hy).2.2 s (hs s hu)).2 (d.tangent hu.1 (hD s hu)).1
  refine ⟨_,(d.tangent ht.1 (hD t (right_mem_Icc.mpr ht.1))).2,?_⟩
  have h1 := Turn.decreases ht.1 (f := fun u => (Pilot.block (J (y,u))).det)
    (fun s hu => ⟨_,hd s hu,le_rfl⟩)
  have h2 := Turn.decreases ht.1 (f := fun u => -(Pilot.block (J (y,u))).det)
    (fun s hu => ⟨_,(hd s hu).neg,by simp⟩)
  rw [le_antisymm h1 (neg_le_neg_iff.mp h2),(hα y hy).2.1]
  exact LinearMap.det_id

end System

end
end Tidal.Pilot
