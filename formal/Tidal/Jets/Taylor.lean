import Tidal.Jets.Reality

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Jets
noncomputable section
open scoped NNReal

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  {f g : ℂ × P → ℂ} {p : P} {x : ℂ × P} {r t : ℝ}
  {R : Set P} {c h : ℕ → ℂ × P → ℂ} {m i : ℕ}

/-- Taylor extension in the spatial variable, with arbitrary joint
holomorphic dependence of the coefficients on the parameters. -/
def taylor : ℕ → (ℕ → ℂ × P → ℂ) → ℂ × P → ℂ
  | 0, _ => 0
  | n+1, c => extend (c 0) (taylor n (fun k => c (k+1)))

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
theorem taylor_real (hc : ∀ i < m, RealOn R (c i)) : RealOn R (taylor m c) := by
  induction m generalizing c with
  | zero => exact .zero R
  | succ m ih =>
    rw [taylor]
    exact (hc 0 (by omega)).extend (ih fun k hk => hc _ (by omega))

variable [FiniteDimensional ℂ P]

theorem taylor_spec (hc : ∀ i < m, Local (0,p) (c i)) :
    Local (0,p) (taylor m c) ∧
    ∀ i < m, (D (axis P))^[i] (taylor m c) (0,p) = c i (0,p) := by
  induction m generalizing c with
  | zero => exact ⟨Local.const _ 0, fun _ hi => by omega⟩
  | succ m ih =>
    have h := ih (c := fun k => c (k+1)) fun k hk => hc _ (by omega)
    have h₀ := hc 0 (by omega)
    rw [taylor]
    refine ⟨(integration p).localFn h₀ h.1,?_⟩
    rintro (_|i) hi
    · exact center _ _ _
    · rw [Function.iterate_succ_apply]
      exact (Same.germ (n := m) ((integration p).derivative h₀ h.1) i
        (by omega)).trans (h.2 i (by omega))

theorem taylor_same (hf : Local (0,p) f) (m : ℕ) :
    Same (axis P) (0,p) m (taylor m (fun i => (D (axis P))^[i] f)) f := by
  have h : ∀ i : ℕ, Local (0,p) ((D (axis P))^[i] f) := by
    intro i
    induction i with
    | zero => exact hf
    | succ i ih => rw [Function.iterate_succ_apply']; exact ih.derivative _
  exact (taylor_spec (m := m) (c := fun i => (D (axis P))^[i] f) (fun i _ => h i)).2

end
end Tidal.Jets
