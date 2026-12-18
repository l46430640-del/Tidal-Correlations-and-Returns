import Tidal.Flux.Exclusion
import Tidal.Flux.Slice

open Set Filter Topology Real
namespace Tidal.Flux
noncomputable section
open Turn State MeasureTheory

/-! Almost every regular orbit satisfies the exclusions for its entire
late tail. The constants are countable. -/

def cutLevel : ℝ := 1/√2

theorem level_cut : Level cutLevel := by
  have h : 0 < √(2:ℝ) := by positivity
  unfold Level cutLevel
  rw [mem_Icc,le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

structure Clear (b : ℕ) (x : State) : Prop extends Quiet b x where
  gap : radius b ≤ |reading x-1|
  branch : radius b ≤ |reading x-1/2|
  bit : radius b ≤ |reading x-cutLevel|

def Safe (C : ℝ) (x : State) : Prop :=
  1 ≤ x 0 ∧ ∀ b, Band b (x 0) → Ready b ∧ Envelope C b x ∧ (x 1 = 0 → Clear b x)

def Typical (x : State) :=
  AvoidLow x ∧ Avoid x 1 ∧ Avoid x (1/2) ∧ Avoid x cutLevel

theorem typical_ae : ∀ᵐ x ∂volume, Typical x :=
  low_ae.and ((avoid_ae 1).and ((avoid_ae (1/2)).and (avoid_ae cutLevel)))

variable {x : State} {o : Orbit} {C : ℝ} {b : ℕ}

theorem Typical.tail (h : Typical x) (h0 : o.a = 0) (he : chart o 0 = x) :
    ∃ C : ℕ, 1 ≤ (C:ℝ) ∧ ∀ᶠ t in atTop, Safe C (chart o t) := by
  obtain ⟨C,hC,hb⟩ := envelope h0 he h.1
  obtain ⟨k,hk⟩ := eventually_atTop.1
    (ready.and ((h.2.1 C hC).and ((h.2.2.1 C hC).and (h.2.2.2 C hC))))
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,eventually_ge_atTop (0:ℝ),o.T_atTop.eventually
    (eventually_ge_atTop (scale k))] with t ht ht' hv
  refine ⟨(scale_one _).trans hv,?_⟩
  intro b hu
  obtain ⟨hr,h1,h2,h3⟩ := hk b (hu.index hv)
  have hn := ht b hu
  refine ⟨hr,hn,?_⟩
  intro hs
  specialize h1 t ht'
  specialize h2 t ht'
  specialize h3 t ht'
  dsimp only at h1 h2 h3
  rw [path h0 he ht'] at h1 h2 h3
  have hq := quiet hr hC hs hn h1.1 h1.2.1
  exact ⟨hq,excluded hr hs hn (by norm_num [Level]) hq h1.2.2.1 h1.2.2.2,
    excluded hr hs hn (by norm_num [Level]) hq h2.2.2.1 h2.2.2.2,
    excluded hr hs hn level_cut hq h3.2.2.1 h3.2.2.2⟩

theorem tail_ae :
    ∀ᵐ x ∂volume, ∀ o : Orbit, o.a = 0 → chart o 0 = x →
      ∃ C : ℕ, 1 ≤ (C:ℝ) ∧ ∀ᶠ t in atTop, Safe C (chart o t) :=
  typical_ae.mono fun _ hx _ h0 he => hx.tail h0 he

def Active (x : State) := 0 < (x 2)^2 + j x^2

theorem exists_orbit (ha : Active x) : ∃ o : Orbit, o.a = 0 ∧ chart o 0 = x := by
  obtain ⟨o,h0,hr,hs,hp,hn,hf⟩ := State.start (show 0 < R x from exp_pos _)
    (show 0 < n x from exp_pos _) (show 0 < φ x from exp_pos _) ha
  refine ⟨o,h0,?_⟩
  ext i
  fin_cases i <;> simp [chart,Orbit.T,hr,hs,hp,hn,hf,R,n,φ]

theorem active_chart (h0 : o.a = 0) {t : ℝ} (ht : 0 ≤ t) : Active (chart o t) := by
  have ha := h0.le.trans ht
  have hp := o.amp_pos ha
  have he : 0 < o.e t := (div_pos_iff_of_pos_right (sq_pos_of_pos (o.rpos ha))).mp hp
  unfold Active j
  rw [show R (chart o t) = o.R t from o.area_eq ha]
  exact he

theorem flow_tail (h : Typical x) (ha : Active x) :
    ∃ C : ℕ, 1 ≤ (C:ℝ) ∧ ∀ᶠ t in atTop, Safe C (flow t x) := by
  obtain ⟨o,h0,he⟩ := exists_orbit ha
  obtain ⟨C,hC,hh⟩ := h.tail h0 he
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,eventually_ge_atTop (0:ℝ)] with t ht ht'
  rwa [path h0 he ht']

theorem shift_tail (ha : Active x) {s : ℝ} (hs : 0 < s) (hh : Typical (flow s x)) :
    ∃ C : ℕ, 1 ≤ (C:ℝ) ∧ ∀ᶠ t in atTop, Safe C (flow t x) := by
  obtain ⟨o,h0,he⟩ := exists_orbit ha
  have hu : Active (flow s x) := by rw [path h0 he hs.le]; exact active_chart h0 hs.le
  obtain ⟨C,hC,h⟩ := flow_tail hh hu
  obtain ⟨t,ht⟩ := eventually_atTop.1 h
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (max s (t+s))] with z hz
  have ha := ht (z-s) (by linarith [(max_le_iff.mp hz).2])
  rwa [← flow_add _ (sub_nonneg.mpr (max_le_iff.mp hz).1) hs.le,sub_add_cancel] at ha

theorem transverse_tail (i : Fin 5) (a : ℝ) :
    ∀ᵐ u ∂volume, field (fill i a u) i ≠ 0 → Active (fill i a u) →
      ∃ C : ℕ, 1 ≤ (C:ℝ) ∧ ∀ᶠ t in atTop, Safe C (flow t (fill i a u)) := by
  filter_upwards [slice i a typical_ae one_pos] with u hu hi ha
  obtain ⟨t,ht,h⟩ := hu hi
  exact shift_tail ha ht.1 h

theorem area_tail (T : ℝ) :
    ∀ᵐ u ∂volume, Active (fill 0 T u) →
      ∃ C : ℕ, 1 ≤ (C:ℝ) ∧ ∀ᶠ t in atTop, Safe C (flow t (fill 0 T u)) := by
  filter_upwards [transverse_tail 0 T] with u hu
  exact hu (exp_pos _).ne'

theorem zero_tail :
    ∀ᵐ u ∂volume, (fill 1 0 u) 2 ≠ 0 →
      ∃ C : ℕ, 1 ≤ (C:ℝ) ∧ ∀ᶠ t in atTop, Safe C (flow t (fill 1 0 u)) := by
  filter_upwards [transverse_tail 1 0] with u hu hp
  exact hu hp (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hp) (sq_nonneg _))

def lower (T : ℝ) := 1/(8*T*log T^3)
def clearance (T : ℝ) := 1/(512*log T^9)

structure Exclusions (x : State) : Prop where
  velocity : lower (x 0) ≤ speed x
  left : clearance (x 0) ≤ |reading x-1|
  middle : clearance (x 0) ≤ |reading x-1/2|
  right : clearance (x 0) ≤ |reading x-cutLevel|
  side : tanh (x 0/(2*log (x 0)^2))*gap x ≤ |State.h x-2*n x|

structure Rough (C : ℝ) (x : State) : Prop where
  time : 1 < x 0
  density : lower (x 0) ≤ n x
  energy : State.h x ≤ 4*C/x 0
  twist : |x 4| ≤ 8*C*x 0*log (x 0)^3
  crossing : x 1 = 0 → Exclusions x

theorem Safe.rough (h : Safe C x) (hc : 1 ≤ C) : Rough C x := by
  obtain ⟨b,hb⟩ := band_exists h.1
  obtain ⟨hr,he,hz⟩ := h.2 b hb
  have hs := scale_pos b
  have hw := width_pos b
  have ht := hs.trans_le hb.1
  have hu := (hb.log_bounds hr.index).1
  have hl : 0 < log (x 0) := by linarith
  have h1 : scale b*width b^3 ≤ 8*x 0*log (x 0)^3 := by
    linarith only [mul_le_mul hb.1 (pow_le_pow_left₀ hw.le hu 3) (by positivity) ht.le]
  have h2 : lower (x 0) ≤ cut b :=
    one_div_le_one_div_of_le (by positivity) h1
  have h3 : clearance (x 0) ≤ radius b :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [pow_le_pow_left₀ hw.le hu 9])
  refine ⟨(log_pos_iff ht.le).mp hl,h2.trans he.density,he.energy.trans ?_,he.twist.trans ?_,?_⟩
  · rw [div_le_div_iff₀ hs ht]
    linarith only [mul_le_mul_of_nonneg_left hb.2.le (by linarith : 0 ≤ C)]
  · linarith only [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ C)]
  · intro hx
    have hh := hz hx
    exact ⟨h2.trans hh.speed,h3.trans hh.gap,h3.trans hh.branch,h3.trans hh.bit,
      (separated hr hx hb hh.toQuiet hh.gap).2⟩

/-- The logarithmic bounds and all three avoided levels, simultaneously
for every late return on almost every nontrivial fixed-area datum. -/
theorem rough_ae (T : ℝ) :
    ∀ᵐ u ∂volume, Active (fill 0 T u) →
      ∃ C : ℕ, 1 ≤ (C:ℝ) ∧ ∀ᶠ t in atTop, Rough C (flow t (fill 0 T u)) := by
  filter_upwards [area_tail T] with u hu ha
  obtain ⟨C,hC,h⟩ := hu ha
  exact ⟨C,hC,h.mono fun _ ht => ht.rough hC⟩

end
end Tidal.Flux
