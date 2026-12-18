import Tidal.Selection.Borel

open Set Filter Topology Real
namespace Tidal.Selection
noncomputable section
open Turn State Flux MeasureTheory Shadow

/-! A countable exhaustion of the late data. The inequalities are tested
at every real time, including every zero of s, not just a dense grid. -/

def domain (C : ℝ) := {x : State | ∀ t : ℝ, 0 ≤ t → 2 ≤ flow t x 0 ∧ Rough C (flow t x)}

private def date (x : State) := max 2 (x 0)
private def bulk (C : ℝ) := {x : State |
  2 ≤ x 0 ∧ lower (date x) ≤ n x ∧ State.h x ≤ 4*C/date x ∧
    |x 4| ≤ 8*C*date x*log (date x)^3}
private def sectionBounds := {x : State |
  lower (date x) ≤ speed x ∧ clearance (date x) ≤ |reading x-1| ∧
    clearance (date x) ≤ |reading x-1/2| ∧ clearance (date x) ≤ |reading x-cutLevel| ∧
    tanh (date x/(2*log (date x)^2))*gap x ≤ |State.h x-2*n x|}

private theorem date_cont : Continuous date := continuous_const.max (continuous_apply _)

private theorem date_pos (x : State) : 1 < date x := lt_of_lt_of_le (by norm_num : (1:ℝ)<2)
  (le_max_left ..)

private theorem log_cont : Continuous (fun x => log (date x)) :=
  date_cont.log fun x => (zero_lt_one.trans (date_pos x)).ne'

private theorem lower_cont : Continuous (fun x => lower (date x)) :=
  continuous_const.div ((continuous_const.mul date_cont).mul (log_cont.pow 3)) fun x => by
    have := log_pos (date_pos x)
    have := zero_lt_one.trans (date_pos x)
    change 8*date x*log (date x)^3 ≠ 0
    positivity

private theorem closed_bulk (C : ℝ) : IsClosed (bulk C) :=
  (isClosed_le continuous_const (continuous_apply 0)).inter ((isClosed_le lower_cont cont_n).inter
    ((isClosed_le cont_h (continuous_const.div date_cont
      (fun x => (zero_lt_one.trans (date_pos x)).ne'))).inter
      (isClosed_le (continuous_apply 4).abs
        ((continuous_const.mul date_cont).mul (log_cont.pow 3)))))

private theorem closed_bounds : IsClosed sectionBounds := by
  have hc : Continuous (fun x => clearance (date x)) :=
    continuous_const.div (continuous_const.mul (log_cont.pow 9)) fun x => by
      have := log_pos (date_pos x)
      change 512*log (date x)^9 ≠ 0
      positivity
  have hu : Continuous (fun x => date x/(2*log (date x)^2)) :=
    date_cont.div (continuous_const.mul (log_cont.pow 2)) fun x => by
      have := log_pos (date_pos x)
      change 2*log (date x)^2 ≠ 0
      positivity
  have ht : Continuous (fun x => tanh (date x/(2*log (date x)^2))) := by
    simp only [tanh_eq]
    exact (hu.rexp.sub hu.neg.rexp).div (hu.rexp.add hu.neg.rexp) fun x =>
      (add_pos (exp_pos _) (exp_pos _)).ne'
  exact (isClosed_le lower_cont cont_v).inter ((isClosed_le hc (cont_r.sub continuous_const).abs).inter
    ((isClosed_le hc (cont_r.sub continuous_const).abs).inter
      ((isClosed_le hc (cont_r.sub continuous_const).abs).inter
        (isClosed_le (ht.mul cont_gap) (cont_h.sub (continuous_const.mul cont_n)).abs))))

theorem measurable_domain (C : ℝ) : MeasurableSet (domain C) := by
  have he := (always (closed_bulk C).isOpen_compl (isClosed_univ (X := State))).inter
    (always closed_bounds.isOpen_compl closed_section)
  convert he using 1
  ext x
  simp only [domain,bulk,sectionBounds,mem_ofPred_eq,mem_univ,true_implies,mem_compl_iff,not_not,
    mem_inter_iff]
  constructor
  · intro hx
    constructor
    · intro t ht
      obtain ⟨hT,h⟩ := hx t ht
      rw [date,max_eq_right hT]
      exact ⟨hT,h.density,h.energy,h.twist⟩
    intro t ht hs
    obtain ⟨hT,h⟩ := hx t ht
    rw [date,max_eq_right hT]
    obtain ⟨hv,hl,hm,hr,hh⟩ := h.crossing hs
    exact ⟨hv,hl,hm,hr,hh⟩
  · rintro ⟨hb,hz⟩ t ht
    obtain ⟨hT,h⟩ := hb t ht
    specialize hz t ht
    rw [date,max_eq_right hT] at h hz
    exact ⟨hT,by linarith,h.1,h.2.1,h.2.2,fun hs =>
      ⟨(hz hs).1,(hz hs).2.1,(hz hs).2.2.1,(hz hs).2.2.2.1,(hz hs).2.2.2.2⟩⟩

variable {x : State} {C t : ℝ}

theorem initial (h : x ∈ domain C) : 2 ≤ x 0 ∧ Rough C x := by
  simpa only [flow_zero] using h 0 le_rfl

theorem future_domain (h : x ∈ domain C) (ht : 0 ≤ t) : flow t x ∈ domain C := by
  intro s hs
  simpa only [flow_add x hs ht] using h (s+t) (add_nonneg hs ht)

theorem of_tail (ha : Active x) (hC : 1 ≤ C)
    (h : ∀ᶠ t in atTop, Safe C (flow t x)) :
    ∀ᶠ t in atTop, flow t x ∈ domain C := by
  obtain ⟨o,h0,he⟩ := exists_orbit ha
  obtain ⟨b,hb⟩ := eventually_atTop.1 (h.and (o.T_atTop.eventually (eventually_ge_atTop 2)))
  filter_upwards [eventually_ge_atTop b,eventually_ge_atTop (0:ℝ)] with t ht ht' s hs
  have hv := add_nonneg hs ht'
  obtain ⟨hk,hT⟩ := hb (s+t) (ht.trans (le_add_of_nonneg_left hs))
  rw [← flow_add x hs ht']
  exact ⟨by rw [path h0 he hv]; exact hT,hk.rough hC⟩

theorem active (h : x ∈ domain C) (hz : x 1 = 0) : Active x := by
  have hu := (initial h).2
  have ht := hu.time
  have hp : 0 < lower (x 0) := by
    have := log_pos ht
    have := zero_lt_one.trans ht
    unfold Flux.lower
    positivity
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (abs_pos.mp
    (hp.trans_le (hu.crossing hz).velocity))) (sq_nonneg _)

end
end Tidal.Selection
