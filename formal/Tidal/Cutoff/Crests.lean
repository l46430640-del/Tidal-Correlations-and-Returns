import Tidal.Cutoff.Interleave
import Tidal.Cost.Intermediate
import Tidal.Dual.Polar

open Set Filter Topology Real
namespace Tidal.Cutoff
noncomputable section
open Turn Shadow Pulse Tides Tidal.Frame

variable {a : Train} {C δ d : ℝ} {θ η : ℝ → ℝ} {t u : ℝ} {i : ℕ}

-- At the turn the entire radial energy is potential.
theorem crest_height (h : a.Late C (3/2)) (i : ℕ) :
    a.T i - 2*log (a.T i) ≤ |a.o.s (crest a i)| := by
  have hp := (zero_lt_two.trans_le (h.sizes i).1)
  have hv := a.vpos i
  have ht := (top a i).1.1.le
  have hx := (a.starts i).trans ht
  have he : a.d i ≤ a.o.amp (crest a i) := a.o.amp_le (a.starts i) ht
  rw [a.d_eq,a.o.amp_eq hx,(top a i).2,zero_div,zero_pow (by decide : 2 ≠ 0),
    zero_add,← sq_abs (sinh _),abs_sinh] at he
  have hl := le_of_sq_le_sq he (sinh_nonneg_iff.mpr (abs_nonneg _))
  have hm := log_le_log one_pos (h.speed i)
  rw [log_one,log_mul hv.ne' (by positivity),log_pow,Nat.cast_ofNat] at hm
  have hb := log_le_log (div_pos hv (exp_pos _))
    (hl.trans (show sinh |a.o.s (crest a i)| ≤ exp |a.o.s (crest a i)| by
      rw [← sinh_add_cosh]; exact le_add_of_nonneg_right (cosh_pos _).le))
  rw [log_div hv.ne' (exp_pos _).ne',log_exp,log_exp] at hb
  linarith only [hm,hb]


/-- Quantitative gain over the entire past, even with the coarser
localization applicable to either type of crossing. -/
theorem crest_gain (p : Cutoff.Track a θ C δ) (q : Cutoff.Track a η C d)
    (hu : u ∈ arc a i) (ht : t ∈ arc a (i+1)) (he : event (body a θ t)) :
    3*a.T i/4 - 2*log (a.T i) ≤ depth a.o t - depth a.o (crest a i) ∧
    17*a.T i/32 - 2*log (a.T i) ≤ Cutoff.measure a.o θ t - peak a.o η u := by
  have hm := (p.point ht).middle he
  have hb := (p.point ht).above ht he
  rw [Nat.add_sub_cancel] at hm hb
  have hx := controls ((a.starts i).trans (top a i).1.1.le) ((begin_succ a i).ge.trans ht.1)
  rw [abs_sub_comm] at hx
  have h : 3*a.T i/4 - 2*log (a.T i) ≤ depth a.o t - depth a.o (crest a i) := by
    linarith only [crest_height p.late i,hm,(abs_sub_abs_le_abs_sub ..).trans hx]
  refine ⟨h,?_⟩
  unfold Cutoff.measure
  linarith only [old_peak q hu,hb,h]

theorem late_gauge (C : ℝ) (hd : 0 < δ) :
    ∃ B > 0, ∃ A : ℝ, ∀ w : Pulse.Scan C δ, A ≤ w.a.T (w.j-1) →
      |log (gauge w.pose)| ≤ B*log (w.a.T (w.j-1)) := by
  have hp := start_top C δ
  have h : ∃ B > 0, ∀ᶠ w in scans C δ, |log (gauge w.pose)| ≤ B*log (prev Scan.a Scan.j w) := by
    apply Cost.logarithmic (f := fun w => log (gauge w.pose)) hp
    intro s hu hx hv
    have hn := hp.mono_left hu
    have ep : Prior s Scan.a Scan.j C := by
      refine ⟨.of_forall Scan.good,?_,hv⟩
      filter_upwards [hx,hn.eventually Instant.cheaper,hn.eventually (eventually_ge_atTop 0)]
        with i hi he hh
      change s.height i ≤ prev Scan.a Scan.j i
      linarith only [hi,he,hh]
    obtain ⟨k,hk,hpos⟩ := gauge_full ep (.of_forall Scan.arc) hd (.of_forall Scan.clear)
    filter_upwards [hk.positive hpos,hk.finite (1/2) (by norm_num),hk.ratio hpos.ne' 1 one_pos,
      s.top.eventually (eventually_gt_atTop 0)] with w hw ha hb hh
    rw [abs_of_pos hw,← log_le_log_iff hw (exp_pos _),log_exp] at ha
    rw [abs_of_pos hw,← lt_log_iff_exp_lt hw] at hb
    change |log (gauge (atPoint Scan.a Scan.t Scan.θ w))| < _
    exact abs_lt.mpr ⟨by linarith only [hb],by linarith only [ha,hh]⟩
  obtain ⟨B,hB,h⟩ := h
  exact ⟨B,hB,scan_late h⟩

-- No restriction to an event: this is uniform over the entire sweep.
theorem curvature (C : ℝ) (hd : 0 < δ) :
    ∃ B > 0, ∃ A : ℝ, ∀ w : Pulse.Scan C δ, A ≤ w.a.T (w.j-1) →
      let o := w.a.o
      let κ := Cutoff.K o (fun _ => w.θ) w.t
      0 < κ ∧ |log κ-depth o w.t-log (Dual.Y (o.s w.t) w.θ)/2| ≤ B*log (o.T w.t) := by
  obtain ⟨B,hB,A,h⟩ := late_gauge C hd
  have hp := start_top C δ
  refine ⟨B,hB,scan_late ?_⟩
  filter_upwards [hp.eventually (eventually_ge_atTop A),stable C hd,hp.eventually
    (eventually_gt_atTop 0)] with w hw hs ht
  have hg := h w hw
  have hh := log_scale (θ := fun _ => w.θ) (active w.arc) hs.pos
  refine ⟨hh.1,?_⟩
  rw [hh.2,log_lapse (active w.arc),Dual.Y,one_div,log_inv,root,log_sqrt (cone_pos ..).le]
  refine le_trans ?_ (hg.trans (mul_le_mul_of_nonneg_left
    (log_le_log ht (w.a.o.T_le (w.a.starts _) (arc_slot w.arc).1)) hB.le))
  apply le_of_eq
  apply congrArg abs
  unfold Scan.pose
  ring

end
end Tidal.Cutoff
