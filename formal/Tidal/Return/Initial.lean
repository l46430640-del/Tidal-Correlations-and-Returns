import Tidal.Return.Amplitude
import Tidal.Return.Continuation

open Filter Set Metric Topology Real
namespace Tidal.Turn
noncomputable section

/-! In the logarithmic chart (T, s, p, log n, log phi) the lambda-time
field is smooth everywhere. Its norm stays bounded on each orbit. -/

abbrev State := Fin 5 → ℝ
namespace State

def R (x : State) := exp (-x 0)
def n (x : State) := exp (x 3)
def φ (x : State) := exp (x 4)
def j (x : State) := R x * sinh (x 1)
def h (x : State) := n x + ((x 2)^2 + j x^2 + φ x)/(4*n x)

def field (x : State) : State :=
  ![n x, x 2, -R x^2*sinh (x 1)*cosh (x 1), -φ x/(2*n x), 4*n x - 2*h x]

theorem smooth {k : WithTop ℕ∞} : ContDiff ℝ k field := by
  have hn : ContDiff ℝ k n := (contDiff_apply ℝ ℝ 3).exp
  have hr : ContDiff ℝ k R := (contDiff_apply ℝ ℝ 0).neg.exp
  have hφ : ContDiff ℝ k φ := (contDiff_apply ℝ ℝ 4).exp
  have hs := (contDiff_apply (ι := Fin 5) (n := k) ℝ ℝ 1).sinh
  have hc := (contDiff_apply (ι := Fin 5) (n := k) ℝ ℝ 1).cosh
  have hj : ContDiff ℝ k j := hr.mul hs
  have hh : ContDiff ℝ k h :=
    hn.add (((((contDiff_apply ℝ ℝ 2).pow 2).add (hj.pow 2)).add hφ).div
      (contDiff_const.mul hn) (by intro x; change 4*n x ≠ 0; unfold n; positivity))
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact hn
  · exact contDiff_apply ℝ ℝ 2
  · exact ((hr.pow 2).neg.mul hs).mul hc
  · exact hφ.neg.div (contDiff_const.mul hn) (by intro x; change 2*n x ≠ 0; unfold n; positivity)
  · exact (contDiff_const.mul hn).sub (contDiff_const.mul hh)

variable {t : ℝ} {f : ℝ → State}

theorem radial (hd : HasDerivAt f (field (f t)) t) :
    RadialAt (R ∘ f) (fun u => f u 1) (fun u => f u 2) (n ∘ f) (φ ∘ f) t := by
  have hu : HasDerivAt (fun u => f u 0) (n (f t)) t := hasDerivAt_pi.mp hd 0
  have hl : HasDerivAt (fun u => f u 3) (-φ (f t)/(2*n (f t))) t := hasDerivAt_pi.mp hd 3
  have hψ : HasDerivAt (fun u => f u 4) (4*n (f t)-2*h (f t)) t := hasDerivAt_pi.mp hd 4
  refine ⟨exp_pos _,exp_pos _,exp_pos _,?_,hasDerivAt_pi.mp hd 1,hasDerivAt_pi.mp hd 2,?_,?_⟩
  · convert hu.neg.exp using 1
    all_goals first | rfl | (simp only [Function.comp_apply, R, Pi.neg_apply]; ring)
  · convert hl.exp using 1
    all_goals first | rfl | (simp only [Function.comp_apply,n]; field_simp)
  · convert hψ.exp using 1
    all_goals first | rfl | (simp only [Function.comp_apply, H, h, j, φ]; ring)

theorem constraint (x : State) : 4*n x*(h x-n x) = (x 2)^2+j x^2+φ x := by
  unfold h
  rw [add_sub_cancel_left,mul_div_cancel₀ _ (by unfold n; positivity)]

theorem n_le (x : State) : n x ≤ h x := by
  unfold h n φ
  exact le_add_of_nonneg_right (by positivity)

theorem hpos (x : State) : 0 < h x := (exp_pos _).trans_le (n_le x)

theorem field_bound (x : State) : ‖field x‖ ≤ 2*h x + h x^2 + R x^2 := by
  have hn : 0 < n x := exp_pos _
  have hφ : 0 < φ x := exp_pos _
  have hh := hpos x
  have he : (x 2)^2+j x^2 ≤ h x^2 := by
    linarith only [constraint x, hφ, sq_nonneg (2*n x-h x)]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |n x| ≤ _
    rw [abs_of_pos hn]
    linarith [n_le x,sq_nonneg (h x),sq_nonneg (R x)]
  · change |x 2| ≤ _
    have ha : |x 2| ≤ h x := by
      rw [← sq_le_sq₀ (abs_nonneg _) hh.le,sq_abs]
      linarith [sq_nonneg (j x)]
    linarith [sq_nonneg (h x),sq_nonneg (R x)]
  · change |(-R x^2)*sinh (x 1)*cosh (x 1)| ≤ _
    have hc := congrArg (fun v => R x^2*v) (cosh_sq (x 1))
    unfold j at he
    rw [abs_le]
    constructor <;> linarith only [hc,he,hh,sq_nonneg (x 2),sq_nonneg (R x),
      sq_nonneg (R x*cosh (x 1)+R x*sinh (x 1)),
      sq_nonneg (R x*cosh (x 1)-R x*sinh (x 1))]
  · change |-φ x/(2*n x)| ≤ _
    rw [abs_div,abs_neg,abs_of_pos hφ,abs_of_pos (by positivity : 0 < 2*n x)]
    have hb : φ x / (2*n x) ≤ 2*h x := by
      rw [div_le_iff₀ (by positivity)]
      linarith [constraint x,sq_nonneg (x 2),sq_nonneg (j x),sq_nonneg (n x)]
    linarith [sq_nonneg (h x),sq_nonneg (R x)]
  · change |4*n x - 2*h x| ≤ _
    rw [abs_le]
    constructor <;> linarith [n_le x,sq_nonneg (h x),sq_nonneg (R x)]

theorem confined (x : State) : ODE.Confined field x := by
  intro B hb
  let C := 2*h x + h x^2 + R x^2
  refine ⟨closedBall x (C*B), isCompact_closedBall .., ?_⟩
  intro b ht f hf
  have bound (t : ℝ) (hu : t ∈ Icc 0 b) : ‖deriv f t‖ ≤ C := by
    have hH : h (f t) ≤ h x := by
      rw [← hf.init]
      refine decreases (f := h ∘ f) hu.1 ?_
      intro s hs
      exact ⟨_, (radial (hf.trace s (Icc_subset_Icc_right hu.2 hs))).dH,
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)⟩
    have hR : R (f t) ≤ R x := by
      rw [← hf.init]
      refine decreases (f := R ∘ f) hu.1 ?_
      intro s hs
      have q := radial (hf.trace s (Icc_subset_Icc_right hu.2 hs))
      exact ⟨_,q.hR,mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.lapse.le) q.area.le⟩
    rw [(hf.trace _ hu).deriv]
    apply (field_bound _).trans
    unfold C
    gcongr
    · exact (hpos _).le
    · exact (exp_pos _).le
  have hd := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hf.trace s hs).differentiableAt) bound (convex_Icc ..)
    (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  rw [hf.init,sub_zero,Real.norm_of_nonneg ht.1] at hd
  rw [mem_closedBall,dist_eq_norm]
  exact hd.trans (mul_le_mul_of_nonneg_left ht.2 (by have := hpos x; unfold C; positivity))

theorem solution (x : State) :
    ∃ f : ℝ → State, f 0 = x ∧ ∀ t, 0 ≤ t → HasDerivAt f (field (f t)) t :=
  ODE.ray smooth (confined x)

theorem unique {x : State} {g : ℝ → State} (hf : f 0 = x) (hg : g 0 = x)
    (df : ∀ t, 0 ≤ t → HasDerivAt f (field (f t)) t)
    (dg : ∀ t, 0 ≤ t → HasDerivAt g (field (g t)) t) : EqOn f g (Ici 0) := by
  intro t ht
  have fa : ODE.Arc field x t f := ⟨hf,fun u hu => df u hu.1⟩
  exact fa.unique ⟨hg,fun u hu => dg u hu.1⟩ smooth (right_mem_Icc.mpr ht)

/-- The initial parameters are arbitrary, apart from the sign and
nontriviality conditions. The initial lambda is zero. -/
theorem start {R₀ s₀ p₀ n₀ φ₀ : ℝ} (hr : 0 < R₀) (hn : 0 < n₀) (hφ : 0 < φ₀)
    (ha : 0 < p₀^2+(R₀*sinh s₀)^2) :
    ∃ o : Orbit, o.a = 0 ∧ o.R 0 = R₀ ∧ o.s 0 = s₀ ∧ o.p 0 = p₀ ∧
      o.n 0 = n₀ ∧ o.φ 0 = φ₀ := by
  let x : State := ![-log R₀,s₀,p₀,log n₀,log φ₀]
  obtain ⟨f,hf,df⟩ := solution x
  have hr' : R (f 0) = R₀ := by rw [hf]; change exp (-(-log R₀)) = _; rw [neg_neg,exp_log hr]
  have hs : f 0 1 = s₀ := by rw [hf]; rfl
  have hp : f 0 2 = p₀ := by rw [hf]; rfl
  have hn' : n (f 0) = n₀ := by rw [hf]; exact exp_log hn
  have hφ' : φ (f 0) = φ₀ := by rw [hf]; exact exp_log hφ
  exact ⟨⟨0,R ∘ f,fun u => f u 1,fun u => f u 2,n ∘ f,φ ∘ f,
    fun t ht => radial (df t ht),by simpa only [Function.comp_apply,hp,hr',hs] using ha⟩,
    rfl,hr',hs,hp,hn',hφ'⟩

def chart (o : Orbit) (t : ℝ) : State :=
  ![o.T t,o.s t,o.p t,log (o.n t),log (o.φ t)]

theorem chart_deriv (o : Orbit) (ht : o.a ≤ t) :
    HasDerivAt (chart o) (field (chart o t)) t := by
  have hr : R (chart o t) = o.R t := o.area_eq ht
  have hn : n (chart o t) = o.n t := exp_log (o.npos ht)
  have hφ : φ (chart o t) = o.φ t := exp_log (o.φpos ht)
  have hh : h (chart o t) = H o.R o.s o.p o.n o.φ t := by
    rw [h, j, hn, hφ, hr]; rfl
  have q := o.flow t ht
  rw [hasDerivAt_pi, field, hr, hn, hφ, hh]
  intro i
  fin_cases i
  · exact o.dT ht
  · exact q.hs
  · exact q.hp
  · convert q.hn.log q.lapse.ne' using 1
    all_goals first | rfl | (simp [chart]; ring)
  · convert q.hφ.log q.twist.ne' using 1
    all_goals first | rfl | (simp [chart, mul_div_cancel_right₀ _ q.twist.ne'])

theorem chart_unique (o w : Orbit) (h₀ : o.a = 0) (h₁ : w.a = 0)
    (h : chart o 0 = chart w 0) : EqOn (chart o) (chart w) (Ici 0) :=
  unique h rfl (fun _ ht => chart_deriv o (h₀.le.trans ht))
    (fun _ ht => chart_deriv w (h₁.le.trans ht))

end State
end
end Tidal.Turn
