import Tidal.Data.Shield

open Set Filter Topology Real
namespace Tidal.Domain
noncomputable section
open Turn Tidal.Frame Tidal.Data
open scoped Classical ContDiff

/-! Domain of dependence along the characteristics of the *known*
solution. The comparison domain is bounded by the explicit reach
budget, which need not equal the characteristic distance. -/

variable {o : Orbit} {s t x y v : ℝ}

theorem budget_continuous (o : Orbit) : ContinuousOn (budget o) (Ici o.a) :=
  fun _ ht => (dbudget ht).continuousAt.continuousWithinAt

theorem closed (o : Orbit) (t x : ℝ) : IsClosed (coneAt o t x) := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => budget o p.1)
      {p : ℝ × ℝ | p.1 ∈ Icc o.a t} :=
    (budget_continuous o).comp continuous_fst.continuousOn (fun _ hp => hp.1)
  exact (isClosed_Icc.preimage continuous_fst).isClosed_le
    (continuous_snd.sub continuous_const |>.abs |>.continuousOn)
    (hc.sub continuousOn_const)

theorem compact (o : Orbit) (t x : ℝ) : IsCompact (coneAt o t x) := by
  let b := budget o o.a
  apply (isCompact_Icc (a := o.a) (b := t) |>.prod
    (isCompact_Icc (a := x-b) (b := x+b))).of_isClosed_subset (closed ..)
  intro p hp
  have he : budget o p.1 ≤ b := by
    unfold b budget reach
    gcongr
    exact o.T_le le_rfl hp.1.1
  have hh := abs_le.mp hp.2
  have hb : 0 < budget o t := reach_pos _
  exact ⟨hp.1,by constructor <;> linarith [hh.1,hh.2]⟩

theorem top (ht : o.a ≤ t) (x : ℝ) : (t,x) ∈ coneAt o t x :=
  ⟨⟨ht,le_rfl⟩,by simp⟩

def ray (o : Orbit) (v t x s : ℝ) :=
  x + v*(primitive o.a o.R s - primitive o.a o.R t)

theorem at_tip (o : Orbit) (v t x : ℝ) : ray o v t x t = x := by simp [ray]

theorem tangent (hs : o.a ≤ s) (v t x : ℝ) : HasDerivAt (ray o v t x) (v*o.R s) s := by
  have hc : ContinuousOn o.R (Ici o.a) :=
    fun _ ht => (o.flow _ ht).hR.continuousAt.continuousWithinAt
  exact (((primitive_deriv hc hs).sub_const (primitive o.a o.R t)).const_mul v).const_add x

theorem in_cone (h : SpeedOn o t) (hv : |v| ≤ 1) {p : ℝ × ℝ}
    (hp : p ∈ coneAt o t x) (hs : s ∈ Icc o.a p.1) :
    (s,ray o v p.1 p.2 s) ∈ coneAt o t x := by
  have hc : CausalOn o (ray o v p.1 p.2) s p.1 := by
    intro u hu
    have ht := hs.1.trans hu.1
    refine ⟨_,tangent ht v p.1 p.2,?_⟩
    rw [abs_mul,abs_of_pos (o.rpos ht)]
    exact mul_le_of_le_one_left (o.rpos ht).le hv
  have he := hc.limited (h.mono hp.1.2) hs.1 hs.2
  rw [at_tip,abs_sub_comm] at he
  refine ⟨⟨hs.1,hs.2.trans hp.1.2⟩,?_⟩
  refine (abs_sub_le _ p.2 _).trans ?_
  dsimp only
  linarith only [he,hp.2]

/-- Exponential comparison along a single characteristic. -/
theorem barrier {a b k B : ℝ} {f : ℝ → ℝ} (ht : a ≤ b) (ha : f a = 0)
    (hf : ∀ s ∈ Icc a b, ∃ d, HasDerivAt f d s ∧ |d| ≤ k*(B*exp (k*s))) :
    |f b| ≤ B*exp (k*b)-B*exp (k*a) := by
  have he (s : ℝ) : HasDerivAt (fun u => B*exp (k*u)) (k*(B*exp (k*s))) s := by
    convert! (((hasDerivAt_id' s).const_mul k).exp.const_mul B) using 1
    ring
  have hu := deriv_compare (f := f) (g := fun u => B*exp (k*u)) ht fun s hs => by
    obtain ⟨d,hd,hl⟩ := hf s hs
    exact ⟨_,_,hd,he s,(le_abs_self _).trans hl⟩
  have hl := deriv_compare (f := fun u => -f u) (g := fun u => B*exp (k*u)) ht fun s hs => by
    obtain ⟨d,hd,hl⟩ := hf s hs
    exact ⟨_,_,hd.neg,he s,(neg_le_abs _).trans hl⟩
  rw [abs_le]
  constructor <;> linarith

/-- No integral over a moving space interval is needed. At the
maximum of the weighted error each component gains the strictly
positive initial weight, even if the solution is large. -/
theorem zero {ι : Type} [Fintype ι] {D : ℝ × ℝ → ι → ℝ} {speed : ι → ℝ} {k : ℝ}
    (h : SpeedOn o t) (ht : o.a ≤ t)
    (hv : ∀ i, |speed i| ≤ 1)
    (hc : ContinuousOn D (coneAt o t x))
    (h0 : ∀ p ∈ coneAt o t x, p.1 = o.a → D p = 0)
    (hk : 0 ≤ k)
    (hd : ∀ p ∈ coneAt o t x, ∀ i,
      ∃ d, HasDerivAt (fun s => D (s,ray o (speed i) p.1 p.2 s) i) d p.1 ∧ |d| ≤ k*‖D p‖) :
    D (t,x) = 0 := by
  let G (p : ℝ × ℝ) := ‖D p‖/exp (k*p.1)
  have hg : ContinuousOn G (coneAt o t x) :=
    hc.norm.div (continuous_const.mul continuous_fst).rexp.continuousOn (fun _ _ => (exp_pos _).ne')
  have htip := top ht x
  obtain ⟨p,hp,hmax⟩ := (compact o t x).exists_isMaxOn ⟨_,htip⟩ hg
  have hbound (q) (hq : q ∈ coneAt o t x) : ‖D q‖ ≤ G p*exp (k*q.1) :=
    (div_le_iff₀ (exp_pos _)).mp (hmax hq)
  by_contra hh
  have hb : 0 < G p := lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hh) (exp_pos _)) (hmax htip)
  have hpos : 0 < ‖D p‖ := (div_pos_iff_of_pos_right (exp_pos _)).mp hb
  have hr : ‖D p‖ < ‖D p‖ := by
    rw [pi_norm_lt_iff hpos]
    intro i
    let f := fun s => D (s,ray o (speed i) p.1 p.2 s) i
    have hf : f o.a = 0 := by
      unfold f
      rw [h0 _ (in_cone h (hv i) hp (left_mem_Icc.mpr hp.1.1)) rfl]
      rfl
    have he : |f p.1| ≤ G p*exp (k*p.1)-G p*exp (k*o.a) := by
      apply barrier hp.1.1 hf
      intro s hs
      have hq := in_cone h (hv i) hp hs
      obtain ⟨v,hv',he⟩ := hd _ hq i
      dsimp only at hv'
      have heq : ray o (speed i) s (ray o (speed i) p.1 p.2 s) = ray o (speed i) p.1 p.2 := by
        funext z
        unfold ray
        ring
      rw [heq] at hv'
      exact ⟨_,hv',he.trans (mul_le_mul_of_nonneg_left (hbound _ hq) hk)⟩
    have hu : G p*exp (k*p.1) = ‖D p‖ := div_mul_cancel₀ _ (exp_pos _).ne'
    rw [hu,show f p.1 = D p i by simp [f,at_tip]] at he
    rw [Real.norm_eq_abs]
    exact he.trans_lt (sub_lt_self _ (mul_pos hb (exp_pos _)))
  exact lt_irrefl _ hr

/-- The constant is local to a single finite cone. -/
theorem finite_lip {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ 1 f)
    {g h : ℝ × ℝ → E} (hg : ContinuousOn g (coneAt o t x)) (hh : ContinuousOn h (coneAt o t x)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p ∈ coneAt o t x, ‖f (g p)-f (h p)‖ ≤ L*‖g p-h p‖ := by
  let _ := FiniteDimensional.proper ℝ E
  obtain ⟨A,hA⟩ := (compact ..).exists_bound_of_continuousOn hg
  obtain ⟨B,hB⟩ := (compact ..).exists_bound_of_continuousOn hh
  let r := max A B
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0:E) r).exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max L 0,le_max_right _ _,fun p hp => ?_⟩
  exact (convex_closedBall (0:E) r).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hf.differentiable one_ne_zero y)
    (fun y hy => (hL y hy).trans (le_max_left _ _))
    (by rw [Metric.mem_closedBall,dist_zero_right]; exact (hB _ hp).trans (le_max_right _ _))
    (by rw [Metric.mem_closedBall,dist_zero_right]; exact (hA _ hp).trans (le_max_left _ _))

end
end Tidal.Domain
