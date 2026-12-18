import Tidal.Liouville.Area

open Set Filter Topology Real
namespace Tidal.Liouville
noncomputable section
open Turn Particle Particle.Sky MeasureTheory
open scoped Classical ENNReal

/-! Estimates on the entire circle. The transverse momentum is a
bounded variation function, even with arbitrary incoming boost. -/

open Tidal.Data

theorem convergence {f g : ℝ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (he : ∀ s ≥ 0, ∀ t ≥ s, |f s-f t| ≤ g s-g t) :
    ∃ L, Tendsto f atTop (𝓝 L) ∧ ∀ s ≥ 0, |f s-L| ≤ g s := by
  have hc : Cauchy (map f atTop) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε hε
    obtain ⟨a,ha⟩ := eventually_atTop.1 ((eventually_ge_atTop (0:ℝ)).and
      (hg.eventually (Ioo_mem_nhds (neg_lt_zero.mpr (half_pos hε)) (half_pos hε))))
    refine ⟨f '' Ici a,image_mem_map (Ici_mem_atTop _),?_⟩
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
    obtain ⟨hs',h1,h2⟩ := ha s hs
    obtain ⟨ht',h3,h4⟩ := ha t ht
    rw [Real.dist_eq]
    rcases le_total s t with h|h
    · exact (he s hs' t h).trans_lt (by linarith)
    rw [abs_sub_comm]
    exact (he t ht' s h).trans_lt (by linarith)
  obtain ⟨L,hL⟩ := cauchy_map_iff_exists_tendsto.mp hc
  refine ⟨L,hL,fun s hs => ?_⟩
  have hu := le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hL).abs)
    (tendsto_const_nhds.sub hg) ((eventually_ge_atTop s).mono (he s hs))
  simpa using hu

theorem variation {f g : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hd : ∀ u ∈ Icc s t, ∃ b d, HasDerivAt f b u ∧ HasDerivAt g d u ∧ |b| ≤ -d) :
    |f s-f t| ≤ g s-g t := by
  have hu := deriv_compare (f := f) (g := fun u => -g u) hst fun u h => by
    obtain ⟨b,d,hb,hg,he⟩ := hd u h
    exact ⟨_,_,hb,hg.neg,(le_abs_self b).trans he⟩
  have hl := deriv_compare (f := g) (g := f) hst fun u h => by
    obtain ⟨b,d,hb,hg,he⟩ := hd u h
    exact ⟨_,_,hg,hb,by linarith only [he,neg_le_abs b]⟩
  rw [abs_sub_le_iff]
  constructor <;> linarith

variable {o : Orbit} {C t : ℝ} {a : Mark} {p : ℝ → Plane}

theorem vanishes_R (o : Orbit) : Tendsto o.R atTop (𝓝 0) :=
  (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp o.T_atTop)).congr'
    ((eventually_ge_atTop o.a).mono fun _ ht => o.area_eq ht)

theorem vanishes_budget (o : Orbit) : Tendsto (budget o) atTop (𝓝 0) := by
  have hh := tendsto_neg_atTop_atBot.comp (o.T_atTop.atTop_div_const (by norm_num : (0:ℝ)<2))
  have he := (tendsto_exp_atBot.comp hh).const_mul (2:ℝ)
  rw [mul_zero] at he
  exact he

theorem vanishes_h (h : Tail o C) : Tendsto o.h atTop (𝓝 0) := by
  have hub := tendsto_const_nhds (x := 4*C) |>.div_atTop o.T_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
  · exact (eventually_ge_atTop o.a).mono fun _ ht => (o.hpos ht).le
  filter_upwards [eventually_ge_atTop o.a] with t ht
  have hv := (h.rough t ht).energy
  rw [Flux.chart_h ht] at hv
  exact hv

theorem vanishes_n (h : Tail o C) : Tendsto o.n atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (vanishes_h h) ?_ ?_
  · exact (eventually_ge_atTop o.a).mono fun _ ht => (o.npos ht).le
  exact (eventually_ge_atTop o.a).mono fun _ ht => (o.n_lt ht).le

theorem phi_le (ht : o.a ≤ t) : √(o.φ t) ≤ o.h t := by
  rw [sqrt_le_iff]
  have he := o.constraint ht
  unfold Orbit.e at he
  refine ⟨(o.hpos ht).le,?_⟩
  linarith only [he,sq_nonneg (o.h t-2*o.n t),sq_nonneg (o.p t),sq_nonneg (o.j t)]

theorem C_upper (ht : o.a ≤ t) : (back o t).C ≤ o.R t+o.h t := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (add_nonneg (o.rpos ht).le (o.hpos ht).le)
  rw [C_eq]
  change o.R t^2+o.j t^2 ≤ _
  have hj := sq_lt_sq₀ (abs_nonneg _) (o.hpos ht).le |>.mpr (o.j_lt ht)
  rw [sq_abs] at hj
  nlinarith only [hj,mul_pos (o.rpos ht) (o.hpos ht)]

theorem R_le_one (h : Tail o C) (ht : o.a ≤ t) : o.R t ≤ 1 := by
  rw [← o.area_eq ht,exp_le_one_iff]
  linarith only [(h.large _ ht).1]

def M (a : Mark) := 5+2*|a.m|+|a.k|+(|a.c|+3)*|a.m|

theorem M_pos (a : Mark) : 0 < M a := by unfold M; positivity

theorem bounds (h : Tail o C) (ht : o.a ≤ t) (a : Mark) :
    cost a (back o t) ≤ M a ∧ weight a (back o t) ≤ M a := by
  have hh := h.energy t ht
  have hj := (o.j_lt ht).le.trans hh
  have hp := (o.p_lt ht).le.trans hh
  have hr := R_le_one h ht
  have hc := C_upper ht
  have hs := (phi_le ht).trans hh
  have he := abs_nonneg a.m
  have hg : 0 < (back o t).C := C_pos (back_good ht)
  have hw : 0 < o.R t := o.rpos ht
  unfold M cost Particle.weight
  change √(o.φ t)*(o.R t+(back o t).C+|a.m| *|o.j t|+|a.m| *|o.p t|) ≤ _ ∧
    |a.k|+(|a.c|+2*|o.h t|+|o.p t|)*|a.m| ≤ _
  rw [abs_of_pos (o.hpos ht)]
  constructor
  · refine (mul_le_of_le_one_left (by positivity) hs).trans ?_
    linarith [abs_nonneg a.k,mul_nonneg (abs_nonneg a.c) he,
      mul_le_of_le_one_right he hj,mul_le_of_le_one_right he hp]
  · linarith only [mul_le_mul_of_nonneg_right
      (show |a.c|+2*o.h t+|o.p t| ≤ |a.c|+3 by linarith) he,he]

end
end Tidal.Liouville
