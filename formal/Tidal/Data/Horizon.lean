import Tidal.Data.Control

open Set Filter Topology Real
namespace Tidal.Data
noncomputable section
open Turn Tidal.Frame
open scoped Classical ContDiff

/-! Characteristic reach in the radial domain, without a bound
on the initial boost. We use a lift of the angle to R. -/

open Flux Selection Shadow

def reach (A : ℝ) := 2*exp (-(A/2))
def budget (o : Orbit) (t : ℝ) := reach (o.T t)

theorem reach_pos (A : ℝ) : 0 < reach A := mul_pos two_pos (exp_pos _)

theorem reach_small {r : ℝ} (hr : 0 < r) : ∀ᶠ A in atTop, reach A < r := by
  filter_upwards [eventually_gt_atTop (-2*log (r/2))] with A ha
  unfold reach
  rw [mul_comm,← lt_div_iff₀ (by norm_num),← log_lt_log_iff (exp_pos _) (by positivity),log_exp]
  linarith

structure Tail (o : Orbit) (C : ℝ) : Prop where
  energy : ∀ t, o.a ≤ t → o.h t ≤ 1
  coarse : ∀ t, o.a ≤ t → 1 ≤ o.n t*o.T t^2
  large : ∀ t, o.a ≤ t → Train.Large (4*C) (3/2) (o.T t)
  rough : ∀ t, o.a ≤ t → Control C (State.chart o t)

variable {u : Base} {C σ l t s : ℝ} {a : Train} {o : Orbit}

theorem tail (hf : Family C σ u) (hl : l ∈ selected C σ u) (ha : Launch a (datum u l)) :
    Tail a.o C := by
  obtain ⟨j,hj⟩ := Timing.chain hf hl ha
  have hp := (ha.sizes hl.1.1 hf.eligible.grow).1
  have hz : a.z 0 = a.o.a := ha.zero.trans ha.start.symm
  refine ⟨?_,fun t ht => (hp.positive hj.late (ha.start.ge.trans ht)).2,?_,?_⟩
  · intro t ht
    exact (a.o.h_le (a.starts 0) (hz.le.trans ht)).trans (hj.late.h_le 0)
  · intro t ht
    exact hj.late.large _ (a.o.T_le (a.starts 0) (hz.le.trans ht))
  · intro t ht
    exact control (hj.rough _ (hz.le.trans ht))

def SpeedOn (o : Orbit) (t : ℝ) :=
  ∀ u ∈ Icc o.a t, o.R u ≤ o.n u*exp (-(o.T u/2))

theorem SpeedOn.mono {b : ℝ} (h : SpeedOn o b) (ht : t ≤ b) : SpeedOn o t :=
  fun u hu => h u ⟨hu.1,hu.2.trans ht⟩

theorem Tail.strict (h : Tail o C) (ht : o.a ≤ t) :
    o.R t < o.n t*exp (-(o.T t/2)) := by
  have h0 := h.coarse _ ht
  have hh := (h.large _ ht).2.2.1
  rw [← o.area_eq ht,exp_neg,exp_neg,← div_eq_mul_inv,inv_lt_iff_one_lt_mul₀ (exp_pos _),
    show exp (o.T t) = exp (o.T t/2)*exp (o.T t/2) by rw [← exp_add]; congr 1; ring]
  field_simp
  linarith only [h0,mul_lt_mul_of_pos_left hh (o.npos ht)]

theorem Tail.speed (h : Tail o C) (ht : o.a ≤ t) :
    o.R t ≤ o.n t*exp (-(o.T t/2)) := (h.strict ht).le

theorem Tail.speedOn (h : Tail o C) (b : ℝ) : SpeedOn o b :=
  fun _ hu => h.speed hu.1

theorem dbudget (ht : o.a ≤ t) :
    HasDerivAt (budget o) (-(o.n t*exp (-(o.T t/2)))) t := by
  convert! ((((o.dT ht).div_const 2).neg).exp.const_mul 2) using 1
  simp only [Pi.neg_apply]
  ring

def CausalOn (o : Orbit) (θ : ℝ → ℝ) (s t : ℝ) :=
  ∀ u ∈ Icc s t, ∃ v, HasDerivAt θ v u ∧ |v| ≤ o.R u

theorem angle_speed (ht : o.a ≤ t) (c θ : ℝ) (d : Frame.Vector) (hd : d.o = 1)
    (hv : metricAt o c t θ d d ≤ 0) : |d.b| ≤ o.R t := by
  have hb := base_pos ht θ
  have he : (base o t θ * d.b)^2 ≤ lapse o t θ^2 := by
    simp only [metricAt,Frame.inner,values,hd] at hv
    nlinarith only [hv,sq_nonneg (U o t θ * (d.x + A₁ o c t θ * d.b +
      shear o c t θ * (d.y + A₂ o t*d.b))),sq_nonneg (V o t θ * (d.y + A₂ o t*d.b))]
  rw [← light] at he
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (o.rpos ht).le
  rw [sq_abs]
  rw [mul_pow,mul_pow,mul_comm (o.R t^2)] at he
  exact le_of_mul_le_mul_left he (by positivity)

/-- The angle estimate telescopes, hence also holds along
piecewise smooth signals. -/
def Path (o : Orbit) (θ : ℝ → ℝ) :=
  ∀ ⦃s t⦄, o.a ≤ s → s ≤ t → |θ t - θ s| ≤ budget o s - budget o t

theorem CausalOn.limited {θ : ℝ → ℝ} (h : CausalOn o θ s t) (ht : SpeedOn o t)
    (hs : o.a ≤ s) (hst : s ≤ t) : |θ t-θ s| ≤ budget o s-budget o t := by
  have h1 := deriv_compare (f := θ) (g := fun u => -budget o u) hst fun u hu => by
    obtain ⟨v,hv,he⟩ := h u hu
    have hh := hs.trans hu.1
    exact ⟨_,_,hv,(dbudget hh).neg,by linarith only [(le_abs_self v).trans (he.trans (ht u ⟨hh,hu.2⟩))]⟩
  have h2 := deriv_compare (f := budget o) (g := θ) hst fun u hu => by
    obtain ⟨v,hv,he⟩ := h u hu
    have hh := hs.trans hu.1
    exact ⟨_,_,dbudget hh,hv,by linarith only [(neg_le_abs v).trans (he.trans (ht u ⟨hh,hu.2⟩))]⟩
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem CausalOn.bound {θ : ℝ → ℝ} (h : CausalOn o θ s t) (ht : Tail o C)
    (hs : o.a ≤ s) (hst : s ≤ t) : |θ t-θ s| ≤ budget o s-budget o t :=
  h.limited (ht.speedOn t) hs hst

theorem path {θ : ℝ → ℝ} (h : Tail o C)
    (hc : ∀ t, o.a ≤ t → ∃ v, HasDerivAt θ v t ∧ |v| ≤ o.R t) : Path o θ :=
  fun _ _ hs ht => CausalOn.bound (fun u hu => hc u (hs.trans hu.1)) h hs ht

end
end Tidal.Data
