import Tidal.Section.Phase

open Set Filter Topology Real
namespace Tidal.Section
noncomputable section
open Turn State Flux MeasureTheory Shadow
open scoped Classical

/-! Joint Borel dependence on the fixed data. A violation at a
crossing projects a countable union of compact sets. -/

open Selection

private def date (x : State) := max 2 (x 0)

private def bulk (c C : ℝ) := {x : State |
  2 ≤ x 0 ∧ low c (date x) ≤ n x ∧ State.h x ≤ C/date x ∧
    |x 4| ≤ C*date x*log (date x)^3}

private def bounds (c : ℝ) := {x : State |
  low c (date x) ≤ speed x ∧ tanh (Xi (date x)/2)*gap x ≤ |State.h x-2*n x| ∧
    margin c (date x) ≤ |reading x-1| ∧ margin c (date x) ≤ |reading x-1/2| ∧
    margin c (date x) ≤ |reading x-cutLevel|}

private theorem date_pos (x : State) : 1 < date x := one_lt_two.trans_le (le_max_left ..)

private theorem date_cont : Continuous date := continuous_const.max (continuous_apply _)
private theorem log_cont : Continuous (fun x => log (date x)) :=
  date_cont.log fun x => (zero_lt_one.trans (date_pos x)).ne'

private theorem low_cont (c : ℝ) : Continuous (fun x => low c (date x)) :=
  continuous_const.div (date_cont.mul (log_cont.pow 3)) fun x =>
    (mul_pos (zero_lt_one.trans (date_pos x)) (pow_pos (log_pos (date_pos x)) _)).ne'

private theorem closed_bulk (c C : ℝ) : IsClosed (bulk c C) :=
  (isClosed_le continuous_const (continuous_apply 0)).inter ((isClosed_le (low_cont c) cont_n).inter
    ((isClosed_le cont_h (continuous_const.div date_cont
      (fun x => (zero_lt_one.trans (date_pos x)).ne'))).inter
      (isClosed_le (continuous_apply 4).abs
        ((continuous_const.mul date_cont).mul (log_cont.pow 3)))))

private theorem closed_bounds (c : ℝ) : IsClosed (bounds c) := by
  have hm : Continuous (fun x => margin c (date x)) :=
    continuous_const.div (log_cont.pow 9)
      (fun x => (pow_pos (log_pos (date_pos x)) _).ne')
  have hu : Continuous (fun x => Xi (date x)/2) :=
    (date_cont.div (log_cont.pow 2)
      (fun x => (pow_pos (log_pos (date_pos x)) _).ne')).div_const _
  have ht : Continuous (fun x => tanh (Xi (date x)/2)) := by
    simp only [tanh_eq]
    exact (hu.rexp.sub hu.neg.rexp).div (hu.rexp.add hu.neg.rexp) fun x =>
      (add_pos (exp_pos _) (exp_pos _)).ne'
  exact (isClosed_le (low_cont c) cont_v).inter
    ((isClosed_le (ht.mul cont_gap) (cont_h.sub (continuous_const.mul cont_n)).abs).inter
      ((isClosed_le hm (cont_r.sub continuous_const).abs).inter
      ((isClosed_le hm (cont_r.sub continuous_const).abs).inter
        (isClosed_le hm (cont_r.sub continuous_const).abs))))

theorem measurable_region (c C : ℝ) : MeasurableSet (region c C) := by
  have he := (always (closed_bulk c C).isOpen_compl (isClosed_univ (X := State))).inter
    (always (closed_bounds c).isOpen_compl closed_section)
  convert he using 1
  ext x
  simp only [region,bulk,bounds,mem_ofPred_eq,mem_univ,true_implies,mem_compl_iff,not_not,
    mem_inter_iff]
  constructor
  · intro hx
    constructor
    · intro t ht
      have h := hx t ht
      rw [date,max_eq_right h.time]
      exact ⟨h.time,h.density,h.energy,h.twist⟩
    intro t ht hs
    have h := hx t ht
    rw [date,max_eq_right h.time]
    obtain ⟨hv,hs,hl,hm,hr⟩ := h.crossing hs
    exact ⟨hv,hs,hl,hm,hr⟩
  · rintro ⟨hb,hz⟩ t ht
    obtain ⟨hT,h⟩ := hb t ht
    specialize hz t ht
    rw [date,max_eq_right hT] at h hz
    exact ⟨hT,h.1,h.2.1,h.2.2,fun hs =>
      ⟨(hz hs).1,(hz hs).2.1,(hz hs).2.2.1,(hz hs).2.2.2.1,(hz hs).2.2.2.2⟩⟩

theorem measurable_sheet (c C σ : ℝ) (u : Base) : MeasurableSet (sheet c C σ u) := by
  have hs : MeasurableSet (side σ) :=
    (isClosed_le continuous_const
      (continuous_const.mul ((continuous_const.mul cont_n).sub cont_h))).measurableSet
  exact (measurable_datum.comp (measurable_const.prodMk measurable_id))
    ((measurable_region c C).inter hs)

open Selection (z)
variable {c C α ν σ : ℝ} {u : Base}

theorem Late.fiber (h : Late c C α ν (u 0)) (hc : 0 < c) (hC : 0 < C)
    (hs : σ = 1 ∨ σ = -1) :
    Fiber (sheet c C σ u) (z u) (2*weight c C (u 0)) := by
  have hw := weight_pos hc hC (h.grow _ le_rfl).time
  refine ⟨measurable_sheet ..,?_,?_,by positivity,fun x hx y hy => h.inverse hc hC hs hy hx⟩
  · exact (measurable_angle.comp
      (measurable_datum.comp (measurable_const.prodMk measurable_id))).aemeasurable
  intro x hx
  exact ⟨(h.law hc hx.1).1,(h.law hc hx.1).2.1⟩

end
end Tidal.Section
