import Tidal.Returns.AxisTime

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State Geometry Quadrature
variable {x : State} {A κ K c θ P : ℝ} {b : Marked.Base} {s r : Model} {o : Orbit}

open scoped ContDiff
variable {T : ℝ} {f g : ℝ → State}

def Evolves (f : ℝ → State) := ∀ t, HasDerivAt f (velocity (f t)) t

theorem smooth_velocity {k : WithTop ℕ∞} : ContDiff ℝ k velocity := by
  have hn : ContDiff ℝ k n := (contDiff_apply ℝ ℝ 3).exp
  exact (hn.inv (fun _ => (exp_pos _).ne')).smul State.smooth

theorem Evolves.smooth (h : Evolves f) : ContDiff ℝ ∞ f := by
  have hm : Differentiable ℝ f := fun s => (h s).differentiableAt
  apply contDiff_infty.mpr
  intro k
  induction k with
  | zero => exact contDiff_zero.mpr hm.continuous
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨hm,by simp,?_⟩
    change ContDiff ℝ k (deriv f)
    rw [show deriv f = _ from funext fun s => (h s).deriv]
    exact smooth_velocity.comp ih

theorem Evolves.segment (h : Evolves f) (A T : ℝ) :
    ODE.Arc (fun x => (T-A) • velocity x) (f A) 1 (fun u => f (A+(T-A)*u)) := by
  refine ⟨by simp,fun u _ => ?_⟩
  have hd : HasDerivAt (fun v => A+(T-A)*v) (T-A) u := by
    simpa using (((hasDerivAt_id' u).const_mul (T-A)).const_add A)
  exact (h _).scomp u hd

theorem Evolves.unique (hf : Evolves f) (hg : Evolves g) (he : f A = g A) : f = g := by
  funext T
  have ha := hf.segment A T
  rw [he] at ha
  have hu := ha.unique (hg.segment A T) ((contDiff_const (c := T-A)).smul smooth_velocity)
  simpa using hu (right_mem_Icc.mpr zero_le_one)

theorem Given.axis (h : Given x κ c θ K b s) (hx : Flux.Active x) :
    Evolves (state s κ θ) ∧ state s κ θ s.A = x ∧
    ∀ T, Flux.Active (state s κ θ T) ∧ s.g.record T = record (state s κ θ T) κ c θ ∧
      constant T κ θ (s.g.record T) = c := by
  obtain ⟨_,_,_,hi,_⟩ := h.behavior ((active_iff x).mp hx)
  exact ⟨hi.deriv,h.start,hi.reconstruct⟩

/-- The radial equations in the area clock have a unique solution on
the whole real line through each nontrivial record. -/
theorem entire_axis (hx : Flux.Active x) (κ : ℝ) :
    ∃! f : ℝ → State, f (x 0+κ) = x ∧ Evolves f := by
  have hp : exp κ*(2*π/exp κ) = 2*π := mul_div_cancel₀ _ (exp_pos κ).ne'
  have hb : Regularity.Start (2*π/exp κ) (0 : Marked.Base) :=
    ⟨fun _ => contDiff_const,fun _ _ => rfl⟩
  obtain ⟨s,hs,_⟩ := solve hx hp one_pos hb 0 0
  obtain ⟨hd,he,_⟩ := hs.axis hx
  rw [hs.time] at he
  exact ⟨_,⟨he,hd⟩,fun _ ha => ha.2.unique hd (ha.1.trans he.symm)⟩

end
end Tidal.Returns
