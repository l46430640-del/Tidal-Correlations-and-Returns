import Tidal.Returns.Main

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State Geometry Quadrature
variable {x : State} {A κ K c θ P : ℝ} {b : Marked.Base} {s r : Model} {o : Orbit}

/-- The full radial Cauchy record in terms of five real numbers
(area time minus log frequency, radius, momentum and two log densities).
It does not require a choice of solution of the radial equations. -/
def record (x : State) (κ c θ : ℝ) : Collar.Piece :=
  ⟨Takeoff.circle (exp κ) (x 1) (x 2) (n x) θ, fun _ => x 4/2-x 3,
    fun z => c+(2*h x-x 2*cos (θ+exp κ*z))/exp κ⟩

theorem chart_record {t : ℝ} (ht : o.a ≤ t) (κ c θ : ℝ) :
    record (chart o t) κ c θ = Collar.base o (exp κ) c t θ := by
  simp only [record,Flux.chart_h ht,Flux.chart_n ht]
  rfl

structure Given (x : State) (κ c θ K : ℝ) (b : Marked.Base) (s : Model) : Prop where
  period : exp κ*s.P = 2*π
  time : s.A = x 0+κ
  twist : s.K = K
  connection : s.b = b
  values : s.g.record s.A = record x κ c θ

theorem Given.initial (hs : Given x κ c θ K b s) (he : chart o o.a = x) :
    Initial s o κ c θ := by
  subst x
  exact ⟨hs.period,hs.time.symm,hs.values.trans (chart_record le_rfl ..)⟩

theorem Given.unique (hs : Given x κ c θ K b s) (hr : Given x κ c θ K b r) :
    s = r := by
  have hP : s.P = r.P := mul_left_cancel₀ (exp_pos κ).ne' (hs.period.trans hr.period.symm)
  have hA := hs.time.trans hr.time.symm
  have hK := hs.twist.trans hr.twist.symm
  have hb := hs.connection.trans hr.connection.symm
  have hd := r.solution.through r.A
  rw [hr.values,← hP,← hA,← hs.values] at hd
  have hg := same s.period (s.solution.through s.A) hd
  cases s
  cases r
  simp only at hP hA hK hb hg
  subst_vars
  rfl

theorem solve (ha : Flux.Active x) (hp : exp κ*P = 2*π) (hk : 0 < K)
    (hb : Regularity.Start P b) (c θ : ℝ) :
    ∃! s, Given x κ c θ K b s := by
  obtain ⟨o,h₀,he⟩ := Flux.exists_orbit ha
  obtain ⟨s,_,hK,hb',hs⟩ := realize o c θ hp hk hb
  have hc : chart o o.a = x := (congrArg (chart o) h₀).trans he
  rw [← hc]
  have hh : Given (chart o o.a) κ c θ K b s :=
    ⟨hs.period,hs.time.symm,hK,hb',hs.values.trans (chart_record le_rfl ..).symm⟩
  exact ⟨s,hh,fun _ hr => hr.unique hh⟩

theorem active_iff (x : State) :
    Flux.Active x ↔ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
  have hr : R x ≠ 0 := (exp_pos _).ne'
  unfold Flux.Active j
  constructor
  · intro ht
    by_contra! hh
    simp [hh.1,hh.2] at ht
  · rintro (hs | hp)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero (mul_ne_zero hr (mt sinh_eq_zero.mp hs)))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hp) (sq_nonneg _)

theorem Given.behavior (hs : Given x κ c θ K b s) (hx : x 1 ≠ 0 ∨ x 2 ≠ 0) :
    ∃ o : Orbit, o.a = 0 ∧ chart o 0 = x ∧ Initial s o κ c θ ∧
      Behavior s (Returns.base o κ c θ) := by
  obtain ⟨o,h₀,he⟩ := Flux.exists_orbit ((active_iff x).2 hx)
  have hi := hs.initial ((congrArg (chart o) h₀).trans he)
  exact ⟨o,h₀,he,hi,hi.behavior⟩

/-- One full-measure set works for every choice of the angular origin,
the additive potential, the twist and both initial connections. -/
theorem Sample.law (h : Sample A κ x) :
    ∃ o : Orbit, o.a = 0 ∧ chart o 0 = x ∧ ∃ C ≥ 1,
      ∀ {s c θ K b}, Given x κ c θ K b s → s.A = A ∧ Initial s o κ c θ ∧
        Behavior s (Returns.base o κ c θ) ∧ Statistics s (Returns.base o κ c θ) C := by
  obtain ⟨o,h₀,he⟩ := h.exists_orbit
  obtain ⟨C,hC,hh⟩ := h.typical
  refine ⟨o,h₀,he,C,hC,?_⟩
  intro s c θ K b hs
  have hi := hs.initial ((congrArg (chart o) h₀).trans he)
  obtain ⟨ha,hstat⟩ := (hh o h₀ he).2 s c θ hi
  exact ⟨ha,hi,hi.behavior,hstat⟩

end
end Tidal.Returns
