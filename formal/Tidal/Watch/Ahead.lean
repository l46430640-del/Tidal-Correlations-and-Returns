import Tidal.Watch.Horizon

open Set Filter Topology Real
namespace Tidal.Watch
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! Forecasts at moving starting positions. The precision may grow
at any rate faster than logarithmic in the event number. -/

structure Typical (x : ℝ) : Prop where
  base : Base x
  moving : Regular {x}

theorem typical : ∀ᵐ x ∂phase, Typical x :=
  (base_ae.and moving_ae).mono fun _ h => ⟨h.1,h.2⟩

structure Precision (M : ℕ → ℝ) : Prop where
  top : Tendsto M atTop atTop
  growth : Tendsto (fun a => log (size a)/M a) atTop (𝓝 0)

variable {x : ℝ} {M : ℕ → ℝ}
variable {ι : Type*} {F : ℝ → ℕ → ι} {r : ℕ → ℝ}

def Accurate (x : ℝ) (M r : ℕ → ℝ) := ∀ᶠ a in atTop,
  |r a-gaussMap^[a] x| ≤ 3/2*exp (-M a)

theorem Typical.forecast (hx : Typical x) (hm : Precision M) :
    Horizon.Rate (fun i => gaussMap^[i] x) M :=
  Horizon.regular (a := id) (x := fun _ => x) hx.moving (fun _ => mem_singleton _) hm.top hm.growth

theorem Typical.prediction (hx : Typical x) (hm : Precision M) (hf : Readout F)
    (hr : Accurate x M r) :
    Tendsto (fun a => common F (r a) (exp (-M a))/M a) atTop (𝓝 (1/h)) := by
  simpa only [one_mul] using (hx.forecast hm).limit hf (r := r)
    (by simpa only [one_mul,Accurate] using hr) one_pos

theorem accurate_of_error {T z : ℕ → ℝ} {α β : ℝ} (ht : Tendsto T atTop atTop)
    (hc : α < β) (hm : ∀ᶠ a in atTop, M a ≤ α*T a)
    (hz : ∀ᶠ a in atTop, |z a-gaussMap^[a] x| ≤ exp (-(β*T a)))
    (hr : ∀ᶠ a in atTop, |r a-z a| ≤ exp (-M a)) : Accurate x M r := by
  filter_upwards [hm,hz,hr,(ht.const_mul_atTop (sub_pos.mpr hc)).eventually
    (eventually_ge_atTop (log 2))] with a ha he hq hu
  have hl : exp (-(β*T a)) ≤ exp (-M a)/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    nth_rw 1 [← exp_log (by norm_num : (0:ℝ)<2)]
    rw [← exp_add,exp_le_exp]
    linarith
  linarith [abs_sub_le (r a) (z a) (gaussMap^[a] x)]

def decimal (a : ℕ) := ((a:ℝ)+1)*log 10

theorem decimal_radius (a : ℕ) : exp (-decimal a) = 1/(10:ℝ)^(a+1) := by
  rw [exp_neg,decimal,← Nat.cast_succ,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<10),one_div]

theorem decimal_precision : Precision decimal := by
  have hp := log_pos (show (1:ℝ)<10 by norm_num)
  refine ⟨(tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const hp,?_⟩
  have hv := ((log_size_zero.mul (tendsto_natCast_div_add_atTop (1:ℝ))).div_const (log 10))
  rw [zero_mul,zero_div] at hv
  apply hv.congr'
  filter_upwards [eventually_gt_atTop 0] with a ha
  rw [div_mul_div_cancel₀ (by positivity : (a:ℝ) ≠ 0),div_div,decimal]

theorem Typical.decimals (hx : Typical x) (hf : Readout F) (hr : Accurate x decimal r) :
    Tendsto (fun a => common F (r a) (1/(10:ℝ)^(a+1))/((a:ℝ)+1)) atTop (𝓝 (log 10/h)) := by
  have hp := log_pos (show (1:ℝ)<10 by norm_num)
  have hu := (hx.prediction decimal_precision hf hr).mul_const (log 10)
  rw [div_mul_eq_mul_div,one_mul] at hu
  apply hu.congr
  intro a
  rw [decimal_radius,decimal,← div_div,div_mul_cancel₀ _ hp.ne']

theorem Typical.full (hx : Typical x) (hm : Precision M)
    (hr : Accurate x M r) (hf : Readout F) : ∀ᶠ a in atTop,
    let e := exp (-M a)
    let n := common F (r a) e
    n ∈ disputed F (r a) e ∧ ∀ y ∈ input (r a) e, ∀ i < n, F y i = F (gaussMap^[a] x) i := by
  have hh := hx.forecast hm
  have he := hh.upper (r := r) (c := 1) hf (by simpa only [one_mul,Accurate] using hr)
    ((div_pos one_pos hpos).trans (lt_add_one _)) ((div_lt_iff₀' hpos).mp (lt_add_one _))
  simp only [one_mul] at he
  filter_upwards [hr,he] with a he hn
  obtain ⟨i,_,hi⟩ := hn
  refine ⟨Nat.sInf_mem ⟨i,hi⟩,fun _ hy _ hj => correct hy ⟨hh.point a,?_⟩ hj⟩
  linarith [exp_pos (-M a)]

end
end Tidal.Watch
