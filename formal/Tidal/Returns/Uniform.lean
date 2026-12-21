import Tidal.Returns.Decay
import Tidal.Mild.Subexponential

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State
open Landing (clock)
variable {o : Orbit} {b t u v κ c A x : ℝ}

def amplitudeSq (z : State) := energy z/R z^2

theorem continued (hb : o.a ≤ b) (hu : 0 ≤ u) :
    Flux.flow u (chart o b) = chart o (u+b) := by
  let f := fun y => chart o (y+b)
  have hd (y : ℝ) (hy : 0 ≤ y) : HasDerivAt f (field (f y)) y := by
    have he := (chart_deriv o (show o.a ≤ y+b by linarith)).scomp y
      ((hasDerivAt_id' y).add_const b)
    rw [one_smul] at he
    exact he
  exact State.unique (f := fun y => Flux.flow y (chart o b)) (g := f) (Flux.flow_zero _)
    (by simp [f]) (fun _ h => Flux.dflow _ h) hd hu

theorem chart_amp (ht : o.a ≤ t) : amplitudeSq (chart o t) = o.amp t := by
  rw [amplitudeSq,energy,j,show R (chart o t) = o.R t from o.area_eq ht]
  rfl

theorem amp_cont : Continuous amplitudeSq := by
  have hr : Continuous R := (continuous_apply 0).neg.rexp
  have hj : Continuous j := hr.mul (continuous_sinh.comp (continuous_apply 1))
  exact ((continuous_apply 2 |>.pow 2).add (hj.pow 2)).div (hr.pow 2)
    fun _ => pow_ne_zero _ (exp_pos _).ne'

/-- Constants can be chosen before selecting the orbit, frequency, or the observation time. -/
def Envelope (S : Set (ℝ × State)) := ∃ c > 0, ∃ A : ℝ, ∀ (o : Orbit) (κ b t : ℝ),
  o.a ≤ b → (κ,chart o b) ∈ S → o.a ≤ t → A ≤ clock o κ t →
  1 ≤ Mild.span o t ∧ Mild.span o t ≤ clock o κ t ∧ c ≤ o.h t*Mild.span o t^2

def entry (m c A u : ℝ) (p : ℝ × State) :=
  let y := Flux.flow u p.2
  y 0+p.1 < A ∧ 12*c < h y ∧ 2*h y < exp p.1 ∧ exp (2*m) < 4*amplitudeSq y

theorem entry_open (m c A : ℝ) (hu : 0 ≤ u) : IsOpen {p | entry m c A u p} := by
  have hv := (Flux.differentiable hu).continuous.comp
    (continuous_snd : Continuous (Prod.snd : ℝ × State → State))
  have hh := Selection.cont_h.comp hv
  have ha := amp_cont.comp hv
  exact (isOpen_lt (((continuous_apply 0).comp hv).add continuous_fst) continuous_const).inter <|
    (isOpen_lt continuous_const hh).inter <| (isOpen_lt (continuous_const.mul hh)
    continuous_fst.rexp).inter (isOpen_lt continuous_const (continuous_const.mul ha))

theorem enter {m : ℝ} (hm : ∀ x ≥ m, Mild.Large x) (hc : 0 < c) (hu : 0 ≤ u) :
    Envelope {p | entry m c A u p} := by
  refine ⟨c,hc,A,fun o κ b t hb he ht hs => ?_⟩
  have h₀ := hb.trans (le_add_of_nonneg_left hu)
  change entry m c A u (κ,chart o b) at he
  simp only [entry,continued hb hu,Flux.chart_h h₀,chart_amp h₀] at he
  obtain ⟨hT,hh,hr,ha⟩ := he
  have hv : u+b ≤ t := by
    by_contra! h
    have hx : o.T (u+b)+κ < A := hT
    unfold clock at hs
    linarith only [hs,hx,o.T_le ht h.le]
  have hl (x : ℝ) (hx : u+b ≤ x) : Mild.Large (Mild.span o x) := by
    apply hm
    change m ≤ Mild.span o x
    rw [← mul_le_mul_iff_right₀ zero_lt_two,← exp_le_exp,Mild.span_eq (h₀.trans hx)]
    exact ha.le.trans (mul_le_mul_of_nonneg_left (o.amp_le h₀ hx) (by norm_num))
  exact ⟨(hl t hv).one,Mild.span_upper ht (le_trans
    (mul_le_mul_of_nonneg_left (o.h_le h₀ hv) zero_le_two) hr.le),
    (show c ≤ o.h (u+b)/12 by linarith only [hh]).trans (Mild.compare h₀ hv hl)⟩

theorem compact_envelope {S : Set (ℝ × State)} (hS : IsCompact S)
    (h : ∀ p ∈ S, Flux.Active p.2) : Envelope S := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp Mild.large_atTop
  apply hS.induction_on (p := Envelope)
  · exact ⟨1,one_pos,0,fun _ _ _ _ _ hx => hx.elim⟩
  · rintro U V hs ⟨c,hc,A,hA⟩
    exact ⟨c,hc,A,fun o κ b t hb hx => hA o κ b t hb (hs hx)⟩
  · rintro U V ⟨c,hc,A,hA⟩ ⟨d,hd,B,hB⟩
    refine ⟨min c d,lt_min hc hd,max A B,fun o κ b t hb hx ht hv => ?_⟩
    rcases hx with hx|hx
    · obtain ⟨hl,hu,hr⟩ := hA o κ b t hb hx ht ((le_max_left _ _).trans hv)
      exact ⟨hl,hu,(min_le_left ..).trans hr⟩
    obtain ⟨hl,hu,hr⟩ := hB o κ b t hb hx ht ((le_max_right _ _).trans hv)
    exact ⟨hl,hu,(min_le_right ..).trans hr⟩
  intro p hp
  obtain ⟨o,ho,hy⟩ := Flux.exists_orbit (h p hp)
  obtain ⟨u,hu,hh,hz⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((o.h_zero.eventually (gt_mem_nhds (by positivity : 0 < exp p.1/2))).and
      ((Mild.divergent o).eventually (eventually_gt_atTop m)))).exists
  have ha := ho.le.trans hu
  let A := o.T u+p.1+1
  let c := o.h u/24
  have he : entry m c A u p := by
    simp only [entry,Flux.path ho hy hu,Flux.chart_h ha,chart_amp ha]
    refine ⟨show o.T u+p.1 < A from lt_add_one _,by unfold c; linarith [o.hpos ha],by linarith,?_⟩
    rw [← Mild.span_eq ha,exp_lt_exp]
    linarith
  exact ⟨_,mem_nhdsWithin_of_mem_nhds ((entry_open m c A hu).mem_nhds he),
    enter hm (div_pos (o.hpos ha) (by norm_num)) hu⟩

/-- Both sides are uniform on compact sets disjoint from the zero-wave locus.
The frequency and the reference slice may also vary. -/
theorem two_sided {S : Set (ℝ × State)} (hS : IsCompact S)
    (h : ∀ p ∈ S, Flux.Active p.2) :
    ∃ c > 0, ∃ C > 0, ∃ A > (0:ℝ), ∀ (o : Orbit) (κ b t : ℝ), o.a ≤ b →
      (κ,chart o b) ∈ S → o.a ≤ t → A ≤ clock o κ t →
      let T := clock o κ t
      let L := Mild.span o t
      √(c*(1+T)/C) ≤ L ∧ L ≤ T ∧
        c/T^2 ≤ c/L^2 ∧ c/L^2 ≤ o.h t ∧ o.h t ≤ C/(1+T) := by
  obtain ⟨c,hc,A,hA⟩ := compact_envelope hS h
  obtain ⟨C,hC,hU⟩ := compact_decay hS
  refine ⟨c,hc,C,hC,max A 1,lt_of_lt_of_le one_pos (le_max_right ..),
    fun o κ b t hb hx ht hu => ?_⟩
  obtain ⟨hl,he,hn⟩ := hA o κ b t hb hx ht ((le_max_left ..).trans hu)
  have hp := zero_lt_one.trans_le hl
  have hv := hp.trans_le he
  have hw := hU o κ b t hb hx ht hv.le
  dsimp
  rw [sqrt_le_iff,div_le_iff₀ hC,div_le_iff₀ (sq_pos_of_pos hp)]
  refine ⟨⟨hp.le,?_⟩,he,div_le_div_of_nonneg_left hc.le (by positivity)
    (pow_le_pow_left₀ hp.le he 2),hn,hw⟩
  rw [le_div_iff₀ (by positivity)] at hw
  linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg (Mild.span o t)),
    mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 1+clock o κ t)]

end
end Tidal.Returns
