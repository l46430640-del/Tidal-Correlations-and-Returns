import Tidal.Selection.Domain

open Set Filter Topology Real
namespace Tidal.Selection
noncomputable section
open Turn State Flux MeasureTheory Shadow

/-! Only weak polynomial bounds are needed by the transverse argument.
In particular both signs of the root gap can be handled uniformly. -/

def grows (C : ℝ) (T : ℝ) :=
  1 < T ∧ 8^10*log T^30 ≤ T ∧ (8*C)^10*log T^30 ≤ T ∧
  256*C*log T^3 ≤ T ∧ 8192*log T^12 ≤ T ∧ 512*log T^9 ≤ T ∧
  8*log T^3 ≤ T ∧ 4*log T^2 ≤ T

theorem log_dominated (k : ℕ) (C : ℝ) : ∀ᶠ T : ℝ in atTop, C*log T^k ≤ T := by
  filter_upwards [tendsto_log_atTop.eventually (dominates one_pos k C),
    eventually_gt_atTop (0:ℝ)] with T h ht
  simpa only [one_mul,exp_log ht] using h.le

theorem growing (C : ℝ) : ∀ᶠ T : ℝ in atTop, grows C T := by
  filter_upwards [eventually_gt_atTop (1:ℝ),log_dominated 30 (8^10),
    log_dominated 30 ((8*C)^10),log_dominated 3 (256*C),log_dominated 12 8192,
    log_dominated 9 512,log_dominated 3 8,log_dominated 2 4]
    with T h0 h1 h2 h3 h4 h5 h6 h7 using ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩

variable {x : State} {C T : ℝ}

theorem polynomial (h : Rough C x) (hg : grows C (x 0)) :
    x 0*State.h x ≤ 4*C ∧ 8*State.h x ≤ x 0*n x ∧
    1 ≤ n x^10*(x 0)^11 ∧ (x 4)^10 ≤ (x 0)^11 := by
  obtain ⟨ht,hd,hb,hl,_⟩ := hg
  have hp := zero_lt_one.trans ht
  have hu := log_pos ht
  have hn : 0 < Flux.lower (x 0) := by unfold Flux.lower; positivity
  refine ⟨(le_div_iff₀' hp).mp h.energy,?_,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left h.energy (by norm_num : (0:ℝ) ≤ 8)).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left h.density hp.le))
    unfold Flux.lower
    field_simp
    linarith only [hl]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hn.le h.density 10) (by positivity))
    unfold Flux.lower
    field_simp
    linarith only [hd]
  · rw [← Even.pow_abs (by decide : Even 10)]
    refine (pow_le_pow_left₀ (abs_nonneg _) h.twist 10).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (x 0)^10)]

theorem tanh_lower (ht : 1 < T) (h : 4*log T^2 ≤ T) :
    1/2 ≤ tanh (T/(2*log T^2)) := by
  have := log_pos ht
  have hu : 2 ≤ T/(2*log T^2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  rw [tanh_eq,le_div_iff₀ (by positivity)]
  linarith [add_one_le_exp (T/(2*log T^2)),exp_le_one_iff.mpr
    (show -(T/(2*log T^2)) ≤ 0 by linarith)]

theorem crossing (h : Rough C x) (hg : grows C (x 0)) (hz : x 1 = 0) :
    1 ≤ speed x*(x 0)^2 ∧ 1 ≤ (1-reading x)*x 0 ∧
    1 ≤ x 0*|reading x-1/2| ∧ 1 ≤ x 0*|reading x-cutLevel| ∧
    1 ≤ (x 0)^2*|2*n x-State.h x| := by
  obtain ⟨ht,_,_,_,hs,hb,hv,hu⟩ := hg
  have hp := zero_lt_one.trans ht
  have hl := log_pos ht
  have hn : 0 < Flux.lower (x 0) := by unfold Flux.lower; positivity
  have hc : 0 < clearance (x 0) := by unfold clearance; positivity
  have hq := h.crossing hz
  have hv' := hn.trans_le hq.velocity
  obtain ⟨hr,_,hh⟩ := reading_eq hz hv'
  have he : clearance (x 0) ≤ 1-reading x := by
    simpa only [abs_of_neg (sub_neg.mpr hr.2), neg_sub] using hq.left
  have hw : 1 ≤ x 0 * clearance (x 0) := by unfold clearance; field_simp; exact hb
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_right hq.velocity (sq_nonneg _)),?_,
    hw.trans (mul_le_mul_of_nonneg_left hq.middle hp.le),
    hw.trans (mul_le_mul_of_nonneg_left hq.right hp.le),?_⟩
  · unfold Flux.lower
    field_simp
    exact hv
  · rw [mul_comm]
    exact hw.trans (mul_le_mul_of_nonneg_left he hp.le)
  have hg : Flux.lower (x 0)*clearance (x 0) ≤ gap x :=
    (mul_le_mul (hq.velocity.trans (gap_sq hz).2.2.le) he hc.le (hpos x).le).trans hh
  rw [abs_sub_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((mul_le_mul (tanh_lower ht hu) hg (mul_pos hn hc).le
      (by linarith only [tanh_lower ht hu])).trans hq.side) (sq_nonneg _))
  unfold Flux.lower clearance
  field_simp
  linarith only [hs]

structure Launch (a : Train) (x : State) : Prop where
  start : a.o.a = 0
  zero : a.z 0 = 0
  chart_zero : chart a.o 0 = x

theorem launch (h : x ∈ domain C) (hz : x 1 = 0) : ∃ a, Launch a x := by
  obtain ⟨o,h0,he⟩ := exists_orbit (active h hz)
  obtain ⟨z,hz,hc⟩ := Orbit.sequence h0.le (show o.s 0 = 0 from by
    change chart o 0 1 = 0; rwa [he])
  exact ⟨⟨o,z,hc⟩,h0,hz,he⟩

variable {a : Train}

theorem Launch.T_eq (ha : Launch a x) : a.T 0 = x 0 := by
  rw [Train.T,ha.zero,← ha.chart_zero]
  rfl

theorem Launch.angle_eq (ha : Launch a x) : Shadow.phase a.r 0 = angle x := by
  rw [← angle_at a ha.start,ha.zero,ha.chart_zero]

theorem Launch.sizes (ha : Launch a x) (h : x ∈ domain C)
    (hg : ∀ T ≥ x 0, grows C T) :
    Transverse.Polynomial a (4*C) ∧ (∀ i, 1 ≤ a.T i*|a.r i-cutLevel|) ∧
       1 ≤ (x 0)^2*|2*n x-State.h x| := by
  have hb (t : ℝ) (ht : 0 ≤ t) : Rough C (chart a.o t) ∧ grows C (a.o.T t) := by
    have hv := (h t ht).2
    rw [path ha.start ha.chart_zero ht] at hv
    exact ⟨hv,hg _ (by rw [← ha.T_eq,Train.T,ha.zero]; exact a.o.T_le ha.start.le ht)⟩
  have h1 (t : ℝ) (ht : 0 ≤ t) :
      a.o.T t*a.o.h t ≤ 4*C ∧ 8*a.o.h t ≤ a.o.T t*a.o.n t ∧
      1 ≤ a.o.n t^10*a.o.T t^11 ∧ Transverse.ψ a.o t^10 ≤ a.o.T t^11 := by
    have hv := polynomial (hb t ht).1 (hb t ht).2
    rw [chart_h (ha.start.le.trans ht),chart_n (ha.start.le.trans ht)] at hv
    exact hv
  have hz (i : ℕ) := ha.start.ge.trans (a.starts i)
  have h2 (i : ℕ) := crossing (hb _ (hz i)).1 (hb _ (hz i)).2 (a.chain i).left
  refine ⟨⟨⟨fun i => (h1 _ (hz i)).1,fun i => (h2 i).1,fun i => ?_,?_⟩,ha.start,ha.zero,
    fun t ht => (h1 t ht).2.2.1,fun t ht => (h1 t ht).2.2.2,fun i => ?_⟩,fun i => ?_,?_⟩
  · simpa only [read_chart] using! (h2 i).2.1
  · rw [ha.zero]; exact fun t ht => (h1 t ht).2.1
  · simpa only [read_chart] using! (h2 i).2.2.1
  · simpa only [read_chart] using! (h2 i).2.2.2.1
  · simpa only [ha.zero,ha.chart_zero] using (h2 0).2.2.2.2

theorem realizes (h : x ∈ domain C) (hz : x 1 = 0) (hg : ∀ T ≥ x 0, grows C T)
    {σ : ℝ} (hs : σ = 1 ∨ σ = -1) (hd : 0 ≤ σ*(2*n x-State.h x)) :
    Transverse.Realizes (4*C) (x 0) (x 2) (φ x) σ (x 3) (angle x) := by
  obtain ⟨a,ha⟩ := launch h hz
  obtain ⟨hp,_,hb⟩ := ha.sizes h hg
  have he : a.H 0 = State.h x := by rw [Train.H,ha.zero,← ha.chart_zero,chart_h ha.start.le]
  have hn : a.o.n 0 = n x := by rw [← ha.chart_zero,chart_n ha.start.le]
  refine ⟨a,⟨hp,hs,?_⟩,ha.T_eq,?_,?_,?_,ha.angle_eq⟩
  · rw [ha.T_eq,he,hn,← abs_of_nonneg hd,abs_mul,
      show |σ| = 1 by rcases hs with rfl|rfl <;> norm_num,one_mul]
    exact hb
  · rw [← ha.chart_zero]; rfl
  · rw [← ha.chart_zero]; exact (exp_log (a.o.φpos ha.start.le)).symm
  · rw [hn,n,log_exp]

end
end Tidal.Selection
