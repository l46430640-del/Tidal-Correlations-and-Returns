import Tidal.AreaWave.Oscillation

open Set Filter Topology Real
namespace Tidal.AreaWave
noncomputable section
open scoped Classical ContDiff
open Weaver

/-! Control the logarithm of the speed by the growth of wave energy.
The initial wave integral need only be strictly positive. -/

def fixed (f : Row) (p : Point) := f p.2
def initialWave (f : Row) := mean (wave (fixed f)) 0
def ceiling (f : Row) (R : ℝ) := mean (total (fixed f)) 0*exp (3*R)

structure Data (f : Row) (B : ℝ) : Prop where
  start : March.Start f B 1
  momentum : ∀ x, a (fixed f) (0,x)*deriv (fun s => f s 1) x + J (fixed f) (0,x) = 0
  positive : 0 < initialWave f

def account (v : Sheet) (t : ℝ) := exp t*mean (wave v) t

theorem funds (v : Sheet) (t : ℝ) : 0 ≤ mean (wave v) t :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => wave_nonneg ..

theorem total_nonneg (v : Sheet) (t : ℝ) : 0 ≤ mean (total v) t :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
    (wave_nonneg ..).trans (wave_total ..)

theorem ceiling_nonneg (f : Row) (R : ℝ) : 0 ≤ ceiling f R :=
  mul_nonneg (total_nonneg ..) (exp_pos _).le

variable {f : Row} {U : Set ℝ} {v : Point → Fin 6 → ℝ} {p : Point} {t x R : ℝ}

variable {B : ℝ}

namespace Slab
variable (h : Slab f U v)
include h

theorem row0 (x : ℝ) : v (0,x) = f x := congrFun h.initial x

theorem wave_start : account v 0 = initialWave f := by
  simp [account,initialWave,mean,wave,E,a,l,w,y,u,z,row0 h,fixed]

theorem momentum (s : Data f B) (x : ℝ) : constraint v (0,x) = 0 := by
  have hh := (angular ((h.sm_b (p := (0,x)) h.start).differentiableAt (by simp))).deriv
  have hb : (fun y => b v (0,y)) = fun y => f y 1 := by
    funext y
    rw [b,row0 h]
  rw [hb] at hh
  rw [constraint,← hh]
  simpa only [a,l,J,w,y,u,z,row0 h,fixed] using s.momentum x

theorem balance (ht : t ∈ U) : HasDerivAt (account v)
    (exp t*(mean (wave v) t + mean (gain v) t)) t := by
  apply ((hasDerivAt_id' t).exp.mul (h.basic ht)).congr_deriv
  simp [mul_add]

theorem no_loss : MonotoneOn (account v) U := by
  apply increasing h.interval
  intro t ht
  refine ⟨_,h.balance ht,mul_nonneg (exp_pos _).le ?_⟩
  have hw := integral (wave v) t fun _ => (h.sm_wave ht).continuousAt
  have hg := integral (gain v) t fun _ => (h.sm_gain ht).continuousAt
  unfold mean
  rw [← intervalIntegral.integral_add (hw.intervalIntegrable ..) (hg.intervalIntegrable ..)]
  exact intervalIntegral.integral_nonneg zero_le_one fun x _ =>
    (mul_nonneg (d_pos _ _).le (wave_nonneg _ _)).trans (revenue ..)

variable (ht : t ∈ U) (hr : |t| ≤ R)
include ht hr

theorem cost : mean (total v) t ≤ ceiling f R := by
  have he : mean (total v) 0 = mean (total (fixed f)) 0 := by
    simp only [mean,total,E,a,d,b,l,w,y,u,z,row0 h,fixed]
  apply (h.growth _ ht).trans
  rw [he,ceiling]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (total_nonneg ..)

theorem capital : account v t ≤ exp R*ceiling f R :=
  mul_le_mul (exp_le_exp.mpr ((le_abs_self _).trans hr))
    ((h.wave_le ht).trans (h.cost ht hr)) (funds ..) (exp_pos _).le

theorem pointwise (s : Data f B) (x y : ℝ) :
    d v (t,x) ≤ exp (ceiling f R)*d v (t,y) := by
  rw [d,d,← exp_add,exp_le_exp]
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans
    ((h.oscillation ht (h.momentum s) x y).trans ((h.wave_le ht).trans (h.cost ht hr))))

theorem debit (s : Data f B) (x : ℝ) :
    d v (t,x)*account v t ≤
      exp (ceiling f R)*(exp t*(mean (wave v) t + mean (gain v) t)) := by
  have hw := integral (wave v) t fun _ => (h.sm_wave ht).continuousAt
  have hg := integral (gain v) t fun _ => (h.sm_gain ht).continuousAt
  rw [account,mul_left_comm,mul_left_comm (exp (ceiling f R))]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  unfold mean
  rw [← intervalIntegral.integral_add (hw.intervalIntegrable ..) (hg.intervalIntegrable ..),
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one (hw.intervalIntegrable .. |>.const_mul _)
    ((continuous_const.mul (hw.add hg)).intervalIntegrable ..)
  intro y _
  exact (mul_le_mul_of_nonneg_right (h.pointwise ht hr s x y) (wave_nonneg ..)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (revenue ..) (exp_pos _).le)

omit hr in
theorem lock (x : ℝ) :
    HasDerivAt (fun r => l v (r,x)+r) (d v (t,x)) t := by
  exact ((at_time (h.sm_l (p := (t,x)) ht) (h.Tl ht)).add (hasDerivAt_id' _)).congr_deriv
    (sub_add_cancel _ _)

theorem log_speed (s : Data f B) (x : ℝ) :
    l v (t,x) ≤ B+R+exp (ceiling f R)*(exp R*ceiling f R)/initialWave f := by
  have he : l v (0,x) ≤ B := by
    rw [l,row0 h]
    exact (le_abs_self _).trans ((norm_le_pi_norm (f x) 0).trans (s.start.small.head x))
  have hi := s.positive
  have hp := ceiling_nonneg f R
  rcases le_total t 0 with ha|ha
  · have hm : MonotoneOn (fun r => l v (r,x)+r) U := by
      apply increasing h.interval
      exact fun r hy => ⟨_,h.lock hy x,(d_pos ..).le⟩
    have h₀ : 0 ≤ exp (ceiling f R)*(exp R*ceiling f R)/initialWave f := by positivity
    linarith [hm ht h.start ha,neg_le_abs t]
  let S := Icc (0:ℝ) t
  have hu : S ⊆ U := h.interval.out h.start ht
  have hm : MonotoneOn (fun r =>
      exp (ceiling f R)*account v r - initialWave f*(l v (r,x)+r)) S := by
    apply increasing ordConnected_Icc
    intro r hy
    have hv : |r| ≤ R := by rw [abs_of_nonneg hy.1]; exact hy.2.trans ((le_abs_self _).trans hr)
    have hz : initialWave f ≤ account v r := (h.wave_start.symm.le).trans
      (h.no_loss h.start (hu hy) hy.1)
    refine ⟨_,((h.balance (hu hy)).const_mul _).sub ((h.lock (hu hy) x).const_mul _),
      sub_nonneg.mpr ?_⟩
    rw [mul_comm (initialWave f)]
    exact (mul_le_mul_of_nonneg_left hz (d_pos ..).le).trans (h.debit (hu hy) hv s x)
  have hk := hm (left_mem_Icc.mpr ha) (right_mem_Icc.mpr ha) ha
  dsimp only at hk
  rw [h.wave_start] at hk
  rw [← sub_le_iff_le_add',le_div_iff₀ hi]
  have hh := mul_le_mul_of_nonneg_left (h.capital ht hr) (exp_pos (ceiling f R)).le
  nlinarith [mul_pos (exp_pos (ceiling f R)) hi,mul_le_mul_of_nonneg_left he hi.le,
    mul_nonneg ((abs_nonneg _).trans hr) hi.le]

theorem twist_bound (s : Data f B) {H : ℝ} (ha : ∀ y, l v (t,y) ≤ H) (x : ℝ) :
    d v (t,x) ≤ exp (ceiling f R)*exp H*ceiling f R := by
  let C := exp (ceiling f R)*exp H
  have he (y : ℝ) : d v (t,x) ≤ C*total v (t,y) := by
    have ht' := (wave_nonneg v (t,y)).trans (wave_total ..)
    have hp : d v (t,y) ≤ a v (t,y)*total v (t,y) := by
      rw [total,mul_div_cancel₀ _ (a_pos ..).ne']
      linarith [E_nonneg v (t,y),d_pos v (t,y)]
    have hp' := hp.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (ha y)) ht')
    unfold C
    rw [mul_assoc]
    exact (h.pointwise ht hr s x y).trans (mul_le_mul_of_nonneg_left hp' (exp_pos _).le)
  have hg := integral (total v) t fun _ => (h.sm_total ht).continuousAt
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (f := fun _ => d v (t,x)) (g := fun y => C*total v (t,y))
    intervalIntegrable_const ((continuous_const.mul hg).intervalIntegrable ..)
    (fun y _ => he y)
  rw [intervalIntegral.integral_const,sub_zero,one_smul,intervalIntegral.integral_const_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (h.cost ht hr) (by unfold C; positivity))

end Slab

theorem caps {B : ℝ} (s : Data f B) (R : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {U v}, Slab f U v → ∀ t ∈ U, |t| ≤ R →
      ∀ x, d v (t,x) ≤ K := by
  let H := B+R+exp (ceiling f R)*(exp R*ceiling f R)/initialWave f
  refine ⟨max 1 (exp (ceiling f R)*exp H*ceiling f R),le_max_left ..,?_⟩
  intro U v h t ht hr x
  exact (h.twist_bound ht hr s (h.log_speed ht hr s) x).trans (le_max_right ..)

end
end Tidal.AreaWave
