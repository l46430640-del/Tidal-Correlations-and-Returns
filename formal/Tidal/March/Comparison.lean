import Tidal.March.Local

open Set Filter Topology Real
namespace Tidal.March
noncomputable section
open scoped Classical ContDiff
open Stability

/-! A two-sided maximum principle on any closed subinterval of
existence. Test only the straight tangent at the point of contact. -/

variable {ι : Type} [Fintype ι] {E : Law ι} {u v : Field ι}
  {P A B K r e t x : ℝ} {U : Set ℝ} {p : Plane}

def curve (p : Plane) (a b s : ℝ) : Plane := (p.1+s*a,p.2+s*(a*b))

theorem along (hu : DifferentiableAt ℝ u p) (a b : ℝ) (i : ι) :
    HasDerivAt (fun s => u (curve p a b s) i)
      (a*(dt u p i + b*dx u p i)) 0 := by
  have he : curve p a b 0 = p := by simp [curve]
  have hc : HasDerivAt (curve p a b) (a,a*b) 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const a).const_add p.1).prodMk
      (((hasDerivAt_id' (0:ℝ)).mul_const (a*b)).const_add p.2)
  have hf := (show DifferentiableAt ℝ u (curve p a b 0) by rwa [he]).hasFDerivAt
  have hd := hf.comp_hasDerivAt 0 hc
  rw [he] at hd
  apply (hasDerivAt_pi.mp hd i).congr_deriv
  rw [show (a,a*b) = a • ((1,0):Plane) + (a*b) • ((0,1):Plane) by simp]
  simp only [dt,dx,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

def Grows (u : Field ι) (A B P r K : ℝ) :=
  (∀ p : Plane, p.1 ∈ uIcc A B → DifferentiableAt ℝ u p) ∧
  (∀ t ∈ uIcc A B, Function.Periodic (slice u t) P) ∧
  (∀ p : Plane, p.1 ∈ uIcc A B → ∀ i, ∃ b, |dt u p i + b*dx u p i| ≤ K*(r+‖u p‖))

theorem pressure (h : Grows u A B P r K) (ht : t ∈ uIcc A B) (h0 : t ≠ A)
    {m k : ℝ} (hl : K < k) (he : r+‖u (t,x)‖ = m*exp (k*|t-A|))
    (hall : ∀ s ∈ uIcc A B, ∀ y, r+‖u (s,y)‖ ≤ m*exp (k*|s-A|))
    (hu : 0 < ‖u (t,x)‖) (hr : 0 ≤ r) : False := by
  let d := |t-A|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr h0)
  let g (s : ℝ) := m*exp (k*((1+s)*d))-r
  have hg : HasDerivAt g (k*d*(r+‖u (t,x)‖)) 0 := by
    rw [he]
    apply ((((((hasDerivAt_id' (0:ℝ)).const_add 1).mul_const d).const_mul k).exp.const_mul m).sub_const
      r).congr_deriv
    simp only [add_zero,one_mul,d]
    ring
  apply lt_irrefl ‖u (t,x)‖
  rw [pi_norm_lt_iff hu]
  intro i
  apply lt_of_le_of_ne (norm_le_pi_norm _ _)
  intro hi
  obtain ⟨b,hb⟩ := h.2.2 (t,x) ht i
  have hf := along (h.1 (t,x) ht) (t-A) b i
  have hq : |u (curve (t,x) (t-A) b 0) i| = g 0 := by
    simp only [curve,g,zero_mul,add_zero,one_mul,d]
    rw [← Real.norm_eq_abs,hi]
    linarith
  have hz := touch hf hg hq
  have hh : ∀ᶠ s in 𝓝[<] (0:ℝ), |u (curve (t,x) (t-A) b s) i| ≤ g s := by
    filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 0 by norm_num)] with s hs
    have hm : t+s*(t-A) ∈ uIcc A B := by
      rw [show t+s*(t-A) = A+(1+s) • (t-A) by simp [add_mul]; ring]
      exact (convex_uIcc A B).add_smul_sub_mem left_mem_uIcc ht
        ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have hp := hall _ hm (x+s*((t-A)*b))
    rw [show t+s*(t-A)-A = (1+s)*(t-A) by ring,abs_mul,
      abs_of_pos (show 0 < 1+s by linarith [hs.1])] at hp
    exact (norm_le_pi_norm _ _).trans (le_sub_iff_add_le'.mpr hp)
  have ha := hz hh
  rw [abs_mul] at ha
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hl hd) (by positivity : 0 < r+‖u (t,x)‖)).not_ge
    (ha.trans (by rw [mul_comm K d,mul_assoc]; exact mul_le_mul_of_nonneg_left hb hd.le))

theorem growth (h : Grows u A B P r K) (hP : 0 < P) (hr : 0 ≤ r) (hK : 0 ≤ K)
    (he : 0 ≤ e) (hi : ∀ x, ‖u (A,x)‖ ≤ e) (x : ℝ) :
    r+‖u (B,x)‖ ≤ (r+e)*exp ((K+1)*|B-A|) := by
  let F (p : Plane) := (r+‖u p‖)/exp ((K+1)*|p.1-A|)
  let S := uIcc A B ×ˢ Icc 0 P
  have hc : IsCompact S := isCompact_uIcc.prod isCompact_Icc
  have hu : ContinuousOn u S := fun q hq => (h.1 q hq.1).continuousAt.continuousWithinAt
  have hf : ContinuousOn F S :=
    (continuousOn_const.add hu.norm).div (by fun_prop) (fun _ _ => (exp_pos _).ne')
  obtain ⟨⟨t,y⟩,⟨ht,_⟩,hm⟩ := hc.exists_isMaxOn
    ⟨(A,0),left_mem_uIcc,left_mem_Icc.mpr hP.le⟩ hf
  let m := F (t,y)
  have hall (s) (hs : s ∈ uIcc A B) (z : ℝ) :
      r+‖u (s,z)‖ ≤ m*exp ((K+1)*|s-A|) := by
    obtain ⟨i,hi,heq⟩ := (h.2.1 _ hs).exists_mem_Ico hP z 0
    rw [zero_add] at hi
    apply (div_le_iff₀ (exp_pos _)).mp
    rw [show u (s,z) = u (s,i) from heq]
    exact hm (show (s,i) ∈ S from ⟨hs,Ico_subset_Icc_self hi⟩)
  apply (hall B right_mem_uIcc x).trans
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  by_contra! hh
  have h0 := mul_lt_mul_of_pos_right hh (exp_pos ((K+1)*|t-A|))
  have h1 : r+‖u (t,y)‖ = m*exp ((K+1)*|t-A|) :=
    (div_mul_cancel₀ _ (exp_pos _).ne').symm
  have h2 := le_mul_of_one_le_right (add_nonneg hr he)
    (one_le_exp (by positivity : 0 ≤ (K+1)*|t-A|))
  have h3 : 0 < ‖u (t,y)‖ := by linarith
  by_cases ha : t = A
  · subst t
    simp only [sub_self,abs_zero,mul_zero,exp_zero,mul_one] at h1
    linarith [hi y]
  exact pressure h ht ha (by linarith) h1 hall h3 hr

theorem Solves.d (h : Solves E P U u) (hp : p.1 ∈ U) : DifferentiableAt ℝ u p :=
  (h.smooth hp).differentiableAt (by simp)

theorem Solves.spatial (h : Solves E P U u) (ht : t ∈ U) (x : ℝ) :
    HasDerivAt (slice u t) (dx u (t,x)) x :=
  (h.d (p := (t,x)) ht).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))

theorem Solves.period_dx (h : Solves E P U u) (ht : t ∈ U) :
    Function.Periodic (slice (dx u) t) P := by
  intro x
  have ha := (h.spatial ht (x+P)).scomp x ((hasDerivAt_id' x).add_const P)
  apply (ha.congr_deriv (show (1:ℝ) • dx u (t,x+P) = _ from one_smul ℝ _)).unique
  exact (h.spatial ht x).congr_of_eventuallyEq (Eventually.of_forall fun y => h.period ht y)

theorem Solves.dx_smooth (h : Solves E P U u) (hp : p.1 ∈ U) :
    ContDiffAt ℝ ∞ (dx u) p :=
  ((h.smooth hp).fderiv_right (by simp)).clm_apply contDiffAt_const

theorem periodic_bound (hP : 0 < P) (hc : ∀ p : Plane, p.1 ∈ uIcc A B → ContinuousAt u p)
    (hp : ∀ t ∈ uIcc A B, Function.Periodic (slice u t) P) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ p : Plane, p.1 ∈ uIcc A B → ‖u p‖ ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_uIcc (a := A) (b := B) |>.prod
    (isCompact_Icc (a := 0) (b := P))).exists_bound_of_continuousOn
      (show ContinuousOn u _ from fun q hq => (hc q hq.1).continuousWithinAt)
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  rintro ⟨t,x⟩ ht
  obtain ⟨y,hy,he⟩ := (hp t ht).exists_mem_Ico hP x 0
  rw [zero_add] at hy
  rw [show u (t,x) = u (t,y) from he]
  exact (hM (t,y) ⟨ht,Ico_subset_Icc_self hy⟩).trans (le_max_right _ _)

variable {V : Set ℝ}

theorem single (hP : 0 < P) (hu : Solves E P U u) (hv : Solves E P V v)
    (hU : uIcc A B ⊆ U) (hV : uIcc A B ⊆ V) (he : slice u A = slice v A) (x : ℝ) :
    u (B,x) = v (B,x) := by
  obtain ⟨D,_,hD⟩ := periodic_bound (u := u) hP (fun _ h => (hu.d (hU h)).continuousAt)
    (fun _ h => hu.period (hU h))
  obtain ⟨H,_,hH⟩ := periodic_bound (u := v) hP (fun _ h => (hv.d (hV h)).continuousAt)
    (fun _ h => hv.period (hV h))
  obtain ⟨R,hR,hr⟩ := periodic_bound (u := dx v) hP
    (fun _ h => (hv.dx_smooth (hV h)).continuousAt) (fun _ h => hv.period_dx (hV h))
  obtain ⟨K,hK⟩ := E.force.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall 0 (max D H)) (isCompact_closedBall _ _)
  obtain ⟨J,hJ⟩ := E.velocity.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall 0 (max D H)) (isCompact_closedBall _ _)
  have hp : 0 ≤ R := by linarith
  have hh : Grows (u-v) A B P 0 (K+J*R) := by
    refine ⟨fun _ h => (hu.d (hU h)).sub (hv.d (hV h)),
      fun _ h => (hu.period (hU h)).sub (hv.period (hV h)),fun p h i => ?_⟩
    refine ⟨E.V (u p) i,?_⟩
    have ha : u p ∈ Metric.closedBall 0 (max D H) := by
      simpa [Metric.mem_closedBall] using (hD p h).trans (le_max_left _ H)
    have hb : v p ∈ Metric.closedBall 0 (max D H) := by
      simpa [Metric.mem_closedBall] using (hH p h).trans (le_max_right D _)
    let z := E.F (u p)-E.F (v p) - (E.V (u p)-E.V (v p))*dx v p
    have hz : dt (u-v) p i + E.V (u p) i*dx (u-v) p i = z i := by
      unfold dt dx
      rw [fderiv_sub (hu.d (hU h)) (hv.d (hV h))]
      change (dt u p-dt v p) i + E.V (u p) i*(dx u p-dx v p) i = _
      rw [hu.flow (hU h),hv.flow (hV h)]
      simp only [z,Pi.sub_apply,Pi.mul_apply]
      ring
    rw [hz,← Real.norm_eq_abs,zero_add,Pi.sub_apply,add_mul]
    apply (norm_le_pi_norm z i).trans
    apply (norm_sub_le _ _).trans
    apply add_le_add (hK.norm_sub_le ha hb)
    rw [mul_right_comm]
    exact (norm_mul_le _ _).trans (mul_le_mul (hJ.norm_sub_le ha hb) (hr p h)
      (norm_nonneg _) (by positivity))
  have h := growth hh hP le_rfl (by positivity) (e := 0) le_rfl
    (fun y => by simp [show u (A,y) = v (A,y) from congrFun he y]) x
  simpa [sub_eq_zero] using h

end
end Tidal.March
