import Tidal.Uniqueness.Separated

open Set Filter Topology Real
namespace Tidal.Uniqueness
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Tidal.Data
open scoped Classical

/-! For a particle with a Killing momentum, twist enforces a
polynomial separation from zero energy, even in the resonant case. -/

variable {o : Orbit} {C t : ℝ} {a : Mark} {p r : ℝ → Plane} {q : Plane}

theorem signed_L (h : Tail o C) (ha : a.m ≠ 0 ∨ a.k ≠ 0) (p : ℝ → Plane) :
    ∃ d, ∀ᶠ t in atTop, o.n t ≤ d*(back o t).L a (p t 0) := by
  have he (t : ℝ) (ht : o.a ≤ t) : let w := 2*o.h t-o.p t*cos (p t 0); o.n t ≤ w ∧ w ≤ 3*o.h t := by
    have hh : |o.p t*cos (p t 0)| ≤ o.h t := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (o.p_lt ht).le
    constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,o.n_lt ht]
  by_cases hz : a.k-a.c*a.m = 0
  · have hm : a.m ≠ 0 := by rintro h0; simp [h0] at hz; simp [h0,hz] at ha
    refine ⟨-1/a.m,?_⟩
    filter_upwards [eventually_ge_atTop o.a] with t ht
    refine (he t ht).1.trans_eq ?_
    simp only [Sky.L,Sky.Q,back,sub_eq_zero.mp hz]
    field_simp
    ring
  let d := 2/(a.k-a.c*a.m)
  have hd : d*(a.k-a.c*a.m) = 2 := div_mul_cancel₀ _ hz
  refine ⟨d,?_⟩
  have hb := (vanishes_h h).const_mul (3*|d*a.m|)
  rw [mul_zero] at hb
  filter_upwards [eventually_ge_atTop o.a,hb.eventually_le_const zero_lt_one] with t ht hb'
  obtain ⟨h1,h2⟩ := he t ht
  have hl := mul_le_mul_of_nonneg_left h2 (abs_nonneg (d*a.m))
  have hc := le_abs_self (d*a.m*(2*o.h t-o.p t*cos (p t 0)))
  rw [abs_mul,abs_of_pos ((o.npos ht).trans_le h1)] at hc
  simp only [Sky.L,Sky.Q,back]
  linarith only [hl,hc,hd,hb',o.n_lt ht,h.energy _ ht]

theorem remaining (h : Tail o C) (K : ℝ) :
    ∀ᶠ t in atTop, K*budget o t ≤ o.n t^2 := by
  filter_upwards [eventually_ge_atTop o.a,o.T_atTop.eventually
    (Shadow.dominates (by norm_num : (0:ℝ)<1/2) 4 (2*K))] with t ht he
  have hz := h.coarse _ ht
  have hx : 0 < o.T t := zero_lt_one.trans_le (one_le_two.trans (h.large _ ht).1)
  unfold budget reach
  rw [exp_neg]
  rw [show (1:ℝ)/2*o.T t = o.T t/2 by ring] at he
  field_simp
  apply le_of_mul_le_mul_right _ (pow_pos hx 4)
  linarith only [he,mul_le_mul_of_nonneg_right (one_le_pow₀ hz (n := 2)) (exp_pos (o.T t/2)).le]

theorem momentum_lower (h : Tail o C) (hp : Flight o a p) (hp' : Arrives o a p q)
    (ha : a.m ≠ 0 ∨ a.k ≠ 0) (hz : q 1 = 0) :
    ∃ U ≥ (1:ℝ), ∀ᶠ t in atTop, o.n t^2 ≤ U*|p t 1| := by
  obtain ⟨d,hd⟩ := signed_L h ha p
  obtain ⟨T,hT⟩ := eventually_atTop.mp hd
  let D := |d| *Liouville.M a
  refine ⟨1+2*|d|,by simp,?_⟩
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop 0,remaining h (2*D)] with s hs hs' hb
  let f := fun u => o.n u^2-D*budget o u
  let g := fun u => d*p u 1
  have hu (t : ℝ) (ht : s ≤ t) : g t-g s ≤ f t-f s := by
    apply deriv_compare ht
    intro y hy
    have hx := hp.zero.le.trans (hs'.trans hy.1)
    refine ⟨_,_,(hp.momentum (hs'.trans hy.1)).const_mul _,
      (((o.flow _ hx).hn).pow 2).sub ((dbudget hx).const_mul _),?_⟩
    have hf := (force_le a (p y 0) (p y 1) (back_good hx)).trans (bounds h hx a).1
    have hl := le_abs_self (d*(back o y).force a (p y 0) (p y 1))
    rw [abs_mul] at hl
    have hd' : 0 ≤ D := mul_nonneg (abs_nonneg _) (M_pos a).le
    have hh : d*(back o y).force a (p y 0) (p y 1) ≤ D :=
      hl.trans (mul_le_mul_of_nonneg_left hf (abs_nonneg d))
    norm_num
    linarith only [mul_le_mul_of_nonneg_right (hT _ (hs.trans hy.1)) (o.φpos hx).le,
      mul_le_mul_of_nonneg_right hh (o.rpos hx).le,
      mul_le_mul_of_nonneg_left (h.speed hx) hd']
  have h1 := (tendsto_pi_nhds.mp hp'.tends 1).const_mul d
  have h2 := ((vanishes_n h).pow 2).sub ((vanishes_budget o).const_mul D)
  have he := le_of_tendsto_of_tendsto (h1.sub_const (g s)) (h2.sub_const (f s))
    ((eventually_ge_atTop s).mono hu)
  simp only [hz,f,g] at he
  norm_num at he
  have hl := le_abs_self (d*p s 1)
  rw [abs_mul] at hl
  linarith only [he,hl,hb,abs_nonneg (p s 1)]

theorem polynomial (h : Tail o C) (hp : Flight o a p) (hp' : Arrives o a p q)
    (ha : a.m ≠ 0 ∨ a.k ≠ 0 ∨ q 1 ≠ 0) : Away o a p := by
  have he : ∃ U ≥ (1:ℝ), ∀ᶠ t in atTop, o.n t^2 ≤ U*|p t 1| := by
    by_cases hz : q 1 = 0
    · exact momentum_lower h hp hp' (by simpa [hz] using ha) hz
    have hx := ((vanishes_n h).pow 2).eventually_lt (tendsto_pi_nhds.mp hp'.tends 1).abs
      (by simpa using abs_pos.mpr hz)
    exact ⟨1,le_rfl,hx.mono fun t ht => by rw [one_mul]; exact ht.le⟩
  obtain ⟨U,hu,hU⟩ := he
  refine ⟨U,hu,?_⟩
  filter_upwards [eventually_ge_atTop o.a,hU] with t ht h1
  have hl := h1.trans (mul_le_mul_of_nonneg_left (rho_lt a (p t 0) _ (back_good ht)).le
    (zero_le_one.trans hu))
  unfold packet
  linarith only [one_le_pow₀ (h.coarse _ ht) (n := 2),
    mul_le_mul_of_nonneg_right hl (show 0 ≤ o.T t^4 by positivity)]

end
end Tidal.Uniqueness
