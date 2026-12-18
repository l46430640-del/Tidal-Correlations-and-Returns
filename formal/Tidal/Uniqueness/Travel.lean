import Tidal.Uniqueness.Injective

open Set Filter Topology Real
namespace Tidal.Uniqueness
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Tidal.Data
open scoped Classical

/-! Coordinate reconstruction and terminal momenta, in the gauge
in which both connection potentials vanish at launch. -/

variable {o : Orbit} {C t : ℝ} {a : Mark} {p r : ℝ → Plane} {q : Plane}

def A (o : Orbit) (c : ℝ) := |c|+3*o.h o.a

theorem A_pos (o : Orbit) (c : ℝ) : 0 < A o c := by
  have := o.hpos le_rfl
  unfold A
  positivity

theorem shear_le (ht : o.a ≤ t) (c x : ℝ) : |shear o c t x| ≤ A o c := by
  have hp : |o.p t*cos x| ≤ o.h o.a := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
      ((o.p_lt ht).le.trans (o.h_le le_rfl ht))
  unfold shear A
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hp).1,(abs_le.mp hp).2,o.h_le le_rfl ht,
    o.hpos ht,o.hpos le_rfl,le_abs_self c,neg_le_abs c]

theorem varies {s : ℝ} (hs : o.a ≤ s) (ht : s ≤ t) (c x : ℝ) :
    |A₁ o c s x-A₁ o c t x| ≤ 2*A o c*o.n s-2*A o c*o.n t := by
  apply variation (f := fun v => A₁ o c v x) (g := fun v => 2*A o c*o.n v) ht
  intro u hu
  have hx := hs.trans hu.1
  refine ⟨_,_,dA₁ hx c x,((o.flow _ hx).hn).const_mul (2*A o c),?_⟩
  rw [abs_mul,abs_neg,abs_of_pos (o.φpos hx)]
  linarith only [mul_le_mul_of_nonneg_right (shear_le hx c x) (o.φpos hx).le]

theorem A_le (ht : o.a ≤ t) (c x : ℝ) :
    |A₁ o c t x| ≤ 2*A o c*o.n o.a ∧ |A₂ o t| ≤ 2*o.n o.a := by
  have he := varies le_rfl ht c x
  rw [(connection_zero o c x).1,zero_sub,abs_neg] at he
  constructor
  · linarith only [he,mul_pos (A_pos o c) (o.npos ht)]
  rw [A₂,abs_le]
  constructor <;> linarith only [o.npos le_rfl,o.n_le le_rfl ht,o.npos ht]

theorem potential (hn : Tendsto o.n atTop (𝓝 0)) (h0 : o.a = 0) (c : ℝ) :
    (∃ l : ℝ → ℝ, Continuous l ∧ ∀ {x : ℝ → ℝ} {y : ℝ}, Tendsto x atTop (𝓝 y) →
      Tendsto (fun t => A₁ o c t (x t)) atTop (𝓝 (l y))) ∧
    Tendsto (A₂ o) atTop (𝓝 (2*o.n o.a)) := by
  have he (z : ℝ) : ∃ l, Tendsto (fun t => A₁ o c t z) atTop (𝓝 l) := by
    have hh := hn.const_mul (2*A o c)
    rw [mul_zero] at hh
    obtain ⟨l,hl,_⟩ := convergence (f := fun t => A₁ o c t z) hh
      fun _ hs _ ht => varies (h0.le.trans hs) ht c z
    exact ⟨l,hl⟩
  obtain ⟨l,hl⟩ := he 0
  obtain ⟨r,hr⟩ := he π
  refine ⟨?_,?_⟩
  · refine ⟨fun y => (l+r+(l-r)*cos y)/2,by fun_prop,fun {x y} hx => ?_⟩
    have hf := ((hl.add hr).add ((hl.sub hr).mul ((continuous_cos.tendsto _).comp hx))).div_const 2
    exact hf.congr fun t => by simp only [A₁,cos_zero,cos_pi,Function.comp_apply]; ring
  have hh := (hn.const_sub (o.n o.a)).const_mul 2
  rw [sub_zero] at hh
  exact hh

theorem A_limit (hn : Tendsto o.n atTop (𝓝 0)) (h0 : o.a = 0) (c y : ℝ) :
    (∃ l, ∀ {x : ℝ → ℝ}, Tendsto x atTop (𝓝 y) →
      Tendsto (fun t => A₁ o c t (x t)) atTop (𝓝 l)) ∧
    Tendsto (A₂ o) atTop (𝓝 (2*o.n o.a)) := by
  obtain ⟨⟨g,_,hg⟩,hv⟩ := potential hn h0 c
  exact ⟨⟨g y,fun hx => hg hx⟩,hv⟩

theorem limits (h : Tail o C) (h0 : o.a = 0) {f : ℝ → ℝ} {K : ℝ} (hk : 0 < K)
    (hf : ∀ t ≥ 0, ∃ v, HasDerivAt f v t ∧ |v| ≤ K*o.R t) :
    ∃ l, Tendsto f atTop (𝓝 l) := by
  have hh := (vanishes_budget o).const_mul K
  rw [mul_zero] at hh
  suffices ∀ s ≥ 0, ∀ t ≥ s, |f s-f t| ≤ K*budget o s-K*budget o t by
    obtain ⟨l,hl,_⟩ := convergence hh this
    exact ⟨l,hl⟩
  intro s hs t ht
  apply variation (g := fun v => K*budget o v) ht
  intro v hv
  have hx := h0.le.trans (hs.trans hv.1)
  obtain ⟨b,hb,he⟩ := hf v (hs.trans hv.1)
  refine ⟨_,_,hb,(dbudget hx).const_mul _,?_⟩
  linarith only [he,mul_le_mul_of_nonneg_left (h.speed hx) hk.le]

def firstBound (o : Orbit) (c : ℝ) :=
  (o.R o.a+2*o.h o.a)*o.h o.a + A o c*o.h o.a + 2*A o c*o.n o.a

def secondBound (o : Orbit) := o.h o.a+2*o.n o.a

theorem rate_bounds (ht : o.a ≤ t) (x : ℝ) :
    base o t x ≤ ((o.R o.a+2*o.h o.a)*o.h o.a)*U o t x ∧
    base o t x ≤ o.h o.a*V o t x := by
  have hl := (phi_le ht).trans (o.h_le le_rfl ht)
  have hr := o.rpos ht
  have hu := root_pos (o.s t) x
  constructor
  · rw [U,mul_one_div,le_div_iff₀ hu,base,mul_assoc,← sq,root_sq]
    have hh := (F_le ht x).trans (add_le_add (o.R_le le_rfl ht)
      (mul_le_mul_of_nonneg_left (o.h_le le_rfl ht) two_pos.le))
    change o.R t*cone (o.s t) x ≤ _ at hh
    linarith only [mul_le_mul hh hl (sqrt_nonneg _) (by linarith [o.hpos le_rfl,o.rpos le_rfl])]
  unfold base V
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hr.le) hu.le]

theorem cyclic_le {θ : ℝ → ℝ} {u : ℝ → Velocity} (v : Geodesic o θ u)
    (ht : 0 ≤ t) (c : ℝ) :
    |firstRate o c θ u t| ≤ firstBound o c*o.R t ∧ |secondRate o θ u t| ≤ secondBound o*o.R t := by
  have hx := v.zero.le.trans ht
  have hg := (v.unit _ ht).1
  have hb := base_pos hx (θ t)
  have hr := o.rpos hx
  have hu := U_pos o t (θ t)
  have hw := V_pos hx (θ t)
  obtain ⟨_,h1,h2,h3⟩ := Velocity.spatial (v.unit _ ht)
  have he (a b d : ℝ) (ha : |a| < (u t).G) (hd : 0 < d) (hs : base o t (θ t) ≤ b*d) :
      |rate o θ u t*a/d| ≤ b*o.R t := by
    rw [abs_div,abs_mul,abs_of_pos hd,abs_of_pos (v.rate_pos ht),div_le_iff₀ hd,
      rate,← light,div_mul_eq_mul_div,div_le_iff₀ hg]
    linarith only [mul_lt_mul_of_pos_left ha (mul_pos hr hb),
      mul_le_mul_of_nonneg_left hs (mul_pos hr hg).le]
  have he1 := he _ _ _ h1 hu (rate_bounds hx _).1
  have he2 := he _ _ _ h2 hw (rate_bounds hx _).2
  have he3 : |angleRate o θ u t| ≤ o.R t := by simpa [angleRate] using he _ 1 _ h3 hb (by simp)
  obtain ⟨ha,hb'⟩ := A_le hx c (θ t)
  have ha' := mul_le_mul ha he3 (abs_nonneg _) (mul_pos (mul_pos two_pos (A_pos o c)) (o.npos le_rfl)).le
  have hb'' := mul_le_mul hb' he3 (abs_nonneg _) (mul_pos two_pos (o.npos le_rfl)).le
  have hq := mul_le_mul (shear_le hx c (θ t)) he2 (abs_nonneg _) (A_pos o c).le
  constructor
  · rw [firstRate,mul_sub,← mul_div_assoc,← mul_div_assoc,← mul_assoc,mul_comm _ (shear ..),
      mul_assoc,mul_div_assoc (shear ..)]
    refine (abs_sub _ _).trans ?_
    apply (add_le_add_left (abs_sub _ _) _).trans
    rw [abs_mul (shear ..),abs_mul (A₁ ..)]
    unfold firstBound
    linarith only [ha',hq,he1]
  unfold secondRate secondBound
  apply (abs_sub _ _).trans
  rw [abs_mul (A₂ ..)]
  linarith only [he2,hb'']

def horizon (o : Orbit) := primitive 0 o.R

theorem dhorizon (h0 : o.a = 0) (ht : 0 ≤ t) :
    HasDerivAt (horizon o) (o.R t) t :=
  primitive_deriv (fun _ hu => (o.flow _ (h0.le.trans hu)).hR.continuousAt.continuousWithinAt) ht

/-- Geometric conditions independent of the choice of the starting
slice. The connection is zero on that slice, not on a later section. -/
structure Terminal (o : Orbit) : Prop where
  zero : o.a = 0
  decay : Tendsto o.n atTop (𝓝 0)
  light : ∃ l, Tendsto (horizon o) atTop (𝓝 l)
  arrives : ∀ a p, Tendsto (path o a p) atTop (𝓝 (endpoint o a p))
  faithful : ∀ a, Function.Injective (endpoint o a)

theorem Terminal.of_tail (h : Tail o C) (h0 : o.a = 0) : Terminal o :=
  ⟨h0,vanishes_n h,limits h h0 one_pos (fun _ ht => ⟨_,dhorizon h0 ht,by
    rw [one_mul,abs_of_pos (o.rpos (h0.le.trans ht))]⟩),
    fun a p => (arrival h h0 a p).tends,injective h h0⟩

theorem Terminal.bound (h : Terminal o) {l : ℝ} (hl : Tendsto (horizon o) atTop (𝓝 l))
    {f : ℝ → ℝ} {K : ℝ} (hf : ∀ t ≥ 0, ∃ v, HasDerivAt f v t ∧ |v| ≤ K*o.R t) :
    ∃ L, Tendsto f atTop (𝓝 L) ∧ ∀ t ≥ 0, |f t-L| ≤ K*(l-horizon o t) := by
  have hg := (hl.const_sub l).const_mul K
  rw [sub_self,mul_zero] at hg
  apply convergence hg
  intro s hs t ht
  apply variation ht
  intro u hu
  have hu' := hs.trans hu.1
  obtain ⟨v,hv,he⟩ := hf _ hu'
  exact ⟨_,_,hv,((dhorizon h.zero hu').const_sub l).const_mul K,by simpa using he⟩

end
end Tidal.Uniqueness
