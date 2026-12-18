import Tidal.Particle.Lift

open Set Filter Topology Real
namespace Tidal.Liouville
noncomputable section
open Turn Particle Particle.Sky MeasureTheory
open scoped Classical ENNReal

/-! The derivative tangent to a particle fiber. Only the two by
two determinant matters, even though the flow is autonomous on a
seven-dimensional space. -/

abbrev Map := Phase →L[ℝ] Phase
abbrev Vertical := Plane →L[ℝ] Plane
def insert := ContinuousLinearMap.inr ℝ State Plane
def project := ContinuousLinearMap.snd ℝ State Plane

def block (J : Map) : Vertical := project.comp (J.comp insert)

def mat (J : Vertical) : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix' J.toLinearMap

theorem mat_det (D : Vertical) : (mat D).det = D.det := LinearMap.det_toMatrix' _
theorem mat_apply (D : Vertical) (i j : Fin 2) : mat D i j = D (Pi.single j 1) i := rfl
theorem mat_comp (D J : Vertical) : mat (D.comp J) = mat D * mat J :=
  LinearMap.toMatrix'_comp D.toLinearMap J.toLinearMap

theorem partials (a : Mark) (p : Phase) (i : Fin 2) :
    let A := block (fderiv ℝ (joint a) p)
    let b := sky p.1
    let δ := b.R*p.2 1*b.slope a (p.2 0)/(b.W a (p.2 0) (p.2 1))^3
    mat A i i = ![-δ,δ] i := by
  let b := sky p.1
  let y := p.2
  have hd := ((smooth a (k := 1)).differentiable one_ne_zero p).hasFDerivAt
  have hu : HasDerivAt (fun s => (p.1,Function.update y i s))
      (insert (Pi.single i 1)) (y i) :=
    (hasDerivAt_const (y i) p.1).prodMk (hasDerivAt_update y i (y i))
  have hs : (p.1,Function.update y i (y i)) = p := by simp [y]
  have he := hd.comp_hasDerivAt_of_eq (y i) hu hs.symm
  have hw := W_pos a (y 0) (y 1) (sky_good p.1)
  have h' := hasDerivAt_pi.mp (project.hasFDerivAt.comp_hasDerivAt (y i) he) i
  dsimp only
  rw [mat_apply]
  apply h'.unique
  fin_cases i
  · have h := ((hasDerivAt_const (y 0) (y 1)).div
      (W_x a (y 0) (y 1) (sky_good p.1)) hw.ne').const_mul b.R
    convert! h using 1
    simp [b,y]
    ring
  · have h := (((hasDerivAt_const (y 1) (-b.slope a (y 0))).div
      (W_ρ a (y 0) (y 1) (sky_good p.1)) hw.ne').const_mul b.R).sub_const (b.L a (y 0)*b.φ)
    convert! h using 1
    simp [b,y]
    ring

theorem divergence (a : Mark) (p : Phase) :
    (mat (block (fderiv ℝ (joint a) p))).trace = 0 := by
  simp [Matrix.trace,Matrix.diag,partials,Fin.sum_univ_succ]

variable {J : ℝ → Map} {t : ℝ} {x : Phase} {a : Mark}

theorem constant_det (hd : HasDerivAt J ((fderiv ℝ (joint a) x).comp (J t)) t)
    (hv : ∀ v, (J t (insert v)).1 = 0) :
    HasDerivAt (fun s => (block (J s)).det) 0 t := by
  let D := fderiv ℝ (joint a) x
  have he : block (D.comp (J t)) = (block D).comp (block (J t)) := by
    ext v i
    change (D (J t (insert v))).2 i = (D (0,(J t (insert v)).2)).2 i
    rw [← hv v]
  have hh : HasDerivAt (fun u => mat (block (J u)))
      (mat (block D) * mat (block (J t))) t := by
    rw [← mat_comp,← he]
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    have hj := hd.clm_apply (hasDerivAt_const t (insert (Pi.single j (1 : ℝ))))
    simp only [ContinuousLinearMap.map_zero,add_zero] at hj
    exact hasDerivAt_pi.mp (project.hasFDerivAt.comp_hasDerivAt t hj) i
  simpa only [mat_det,D,divergence,zero_mul] using BianchiIX.hasDerivAt_matrix_det_of_mul hh

open Metric
def Regular (a : Mark) (p : Phase) (s : ℝ) :=
  ∃ D : Vertical, HasFDerivAt (sheet a p.1 s) D p.2 ∧ D.det = 1

theorem vertical {D : Map} (ht : 0 ≤ t) (hd : HasFDerivAt (flow a t) D x) :
    (∀ v, (D (insert v)).1 = 0) ∧ HasFDerivAt (sheet a x.1 t) (block D) x.2 := by
  have hi := hasFDerivAt_prodMk_right (𝕜 := ℝ) x.1 x.2
  have hg := hd.comp x.2 hi
  have he : (fun z : Plane => (flow a t (x.1,z)).1) = fun _ => Flux.flow t x.1 :=
    funext fun z => projection a _ ht
  have hh := (ContinuousLinearMap.fst ℝ State Plane).hasFDerivAt.comp x.2 hg
  have hc : HasFDerivAt (fun z : Plane => (flow a t (x.1,z)).1) (0 : Plane →L[ℝ] State) x.2 :=
    he.symm ▸ (hasFDerivAt_const _ _)
  exact ⟨fun v => DFunLike.congr_fun (hh.unique hc) v,project.hasFDerivAt.comp x.2 hg⟩

theorem local_regular (a : Mark) (p : Phase) :
    ∃ r > (0:ℝ), ∃ ε > (0:ℝ), ∀ y ∈ ball p r, ∀ s ∈ Ioo 0 ε, Regular a y s := by
  obtain ⟨r,hr,ε,hε,α,J,hα,hJ⟩ := Flux.lifted (smooth a) p 0
  refine ⟨r,hr,ε,hε,?_⟩
  intro y hy t ht
  have hs (s : ℝ) (hu : s ∈ Icc 0 t) : s ∈ Ioo (0-ε) (0+ε) :=
    ⟨by linarith [hu.1],by linarith [hu.2,ht.2]⟩
  have hD (s : ℝ) (hu : s ∈ Icc 0 t) : HasFDerivAt (flow a s) (J (y,s)) y := by
    have he : (fun z => α (z,s)) =ᶠ[𝓝 y] flow a s := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      have ha : ODE.Arc (joint a) z s (fun u => α (z,u)) :=
        ⟨(hα z hz).1,fun u hh => ((hα z hz).2.2 u (hs u (Icc_subset_Icc_right hu.2 hh))).1⟩
      exact ha.unique (arc ..) (smooth a) (right_mem_Icc.mpr hu.1)
    have hd := (hJ (y,s) ⟨hy,hs s hu⟩).hasFDerivAt.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y s)
    apply HasFDerivAt.congr_of_eventuallyEq _ he.symm
    convert! hd using 1
    ext z <;> simp
  have hd (s : ℝ) (hu : s ∈ Icc 0 t) :
      HasDerivAt (fun u => (block (J (y,u))).det) 0 s :=
    constant_det ((hα y hy).2.2 s (hs s hu)).2 (vertical hu.1 (hD s hu)).1
  refine ⟨_,(vertical ht.1.le (hD t (right_mem_Icc.mpr ht.1.le))).2,?_⟩
  have h1 := decreases ht.1.le (f := fun u => (block (J (y,u))).det)
    (fun s hu => ⟨_,hd s hu,le_rfl⟩)
  have h2 := decreases ht.1.le (f := fun u => -(block (J (y,u))).det)
    (fun s hu => ⟨_,(hd s hu).neg,by simp⟩)
  rw [le_antisymm h1 (neg_le_neg_iff.mp h2),(hα y hy).2.1]
  exact LinearMap.det_id

end
end Tidal.Liouville
