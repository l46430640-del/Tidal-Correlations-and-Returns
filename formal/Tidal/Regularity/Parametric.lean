import Tidal.Regularity.Limits
import Tidal.Takeoff.Agree

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Regularity
noncomputable section
open scoped NNReal

open Real Stability
open scoped ContDiff ENat
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E × ℝ → ℝ}
  {α : Type*} {l : Filter α} {p : E} {q : α → E} {K : Set ℝ} {ε A P : ℝ}
  {j k : ℕ} {ι : Type} [Fintype ι]

theorem family (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (fun z : E × ℝ => iteratedDeriv k (fun x => f (z.1,x)) z.2) := by
  induction k generalizing f with
  | zero => simpa using! hf
  | succ k ih =>
    let g (z) := fderiv ℝ f z (0,1)
    have he (p : E) : deriv (fun x => f (p,x)) = fun x => g (p,x) := by
      funext x
      exact (((hf.differentiable (by simp) (p,x)).hasFDerivAt.comp_hasDerivAt x)
        ((hasDerivAt_const x p).prodMk (hasDerivAt_id' x))).deriv
    simp_rw [iteratedDeriv_succ',he]
    exact ih (f := g) (((hf.fderiv_right (m := ∞) (by simp))).clm_apply contDiff_const)

omit [NormedSpace ℝ E] in
theorem joint (hf : Continuous f) (hp : Tendsto q l (𝓝 p)) (hk : IsCompact K)
    (hε : 0 < ε) : ∀ᶠ i in l, ∀ x ∈ K, |f (q i,x)-f (p,x)| ≤ ε := by
  have he : ∀ᶠ z : α × ℝ in l ×ˢ 𝓝ˢ K, |f (q z.1,z.2)-f (p,z.2)| ≤ ε := by
    apply hk.mem_prod_nhdsSet_of_forall
    intro x _
    have ht : Tendsto (fun z : α × ℝ => (q z.1,z.2)) (l ×ˢ 𝓝 x) (𝓝 (p,x)) :=
      (hp.comp tendsto_fst).prodMk_nhds tendsto_snd
    have hu : Tendsto (fun z : α × ℝ => (p,z.2)) (l ×ˢ 𝓝 x) (𝓝 (p,x)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_snd
    exact (((hf.continuousAt.tendsto.comp ht).sub
      (hf.continuousAt.tendsto.comp hu)).abs).eventually (ge_mem_nhds (by simpa))
  exact eventually_prod_principal_iff.mp (he.filter_mono
    (Filter.prod_mono le_rfl principal_le_nhdsSet))

theorem joint_derivatives (hf : ContDiff ℝ ∞ f) (hp : Tendsto q l (𝓝 p))
    (hk : IsCompact K) (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ i in l, ∀ x ∈ K, ∀ j ≤ k, |iteratedDeriv j
      ((fun x => f (q i,x)) - (fun x => f (p,x))) x| ≤ ε := by
  have hs (p : E) (x : ℝ) : ContDiffAt ℝ ∞ (fun y => f (p,y)) x :=
    (hf.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hu (j : Fin (k+1)) := joint (family hf j.val).continuous hp hk hε
  filter_upwards [eventually_all.mpr hu] with i hi x hx j hj
  rw [iteratedDeriv_sub (Takeoff.grade (hs _ _) j) (Takeoff.grade (hs _ _) j)]
  exact hi ⟨j,by omega⟩ x hx

theorem parameter {H : E × ℝ → Vec ι} {F : α → Point → Vec ι} {u : Point → Vec ι}
    {d : System ι} (hH : ContDiff ℝ ∞ H) (hp : Tendsto q l (𝓝 p)) (hP : 0 < P)
    (hF : ∀ i, Sol d P (F i)) (hu : Sol d P u)
    (hq : ∀ i x, F i (A,x) = H (q i,x)) (he : ∀ x, u (A,x) = H (p,x)) :
    Approaches l A F u := by
  intro k ε hε
  have hh (a : ι) := joint_derivatives (contDiff_pi.mp hH a) hp
    (isCompact_Icc (a := 0) (b := 0+P)) hε k
  filter_upwards [eventually_all.mpr hh] with i hi x a j hj
  let w := trace (F i) A a-trace u A a
  have hw : (fun x => w (x+P)) = w := by
    funext x
    exact congrArg₂ (· - ·) (congrFun ((hF i).period A x) a) (congrFun (hu.period A x) a)
  have ht := iteratedDeriv_comp_add_const j w P
  rw [hw] at ht
  have hy : Function.Periodic (iteratedDeriv j w) P := fun x => congrFun ht.symm x
  obtain ⟨y,hy',hy''⟩ := hy.exists_mem_Ico hP x 0
  change |iteratedDeriv j w x| ≤ ε
  rw [hy'']
  rw [show w = ((fun x => H (q i,x) a)-(fun x => H (p,x) a)) by
    funext z
    exact congrArg₂ (· - ·) (congrFun (hq i z) a) (congrFun (he z) a)]
  exact hi a y (Ico_subset_Icc_self hy') j hj

end
end Tidal.Regularity
