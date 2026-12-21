import Tidal.Bounds.Vector

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bounds
noncomputable section
open scoped NNReal

variable {α β : Type*} {s : Scale α} {t : Scale β} {i : α}
  {a b : ℝ}
open Jets
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {u v : α → ℂ × P → ℂ}
variable {A : α → ℝ}

theorem difference_jet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] {x : X} {f g : X → ℂ} (e : X)
    (hf : Local x f) (hg : Local x g) (k : ℕ) :
    (D e)^[k] (f-g) =ᶠ[𝓝 x] (D e)^[k] f - (D e)^[k] g := by
  induction k with
  | zero => exact EventuallyEq.rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact (D_congr e ih).trans (D_sub e (hf.iterate e k) (hg.iterate e k))

omit [FiniteDimensional ℂ P] in
theorem Rapid.trace (hu : Rapid s A u) : Rapid s A (fun i p => u i (0,p)) := by
  have hk := line_over s P
  refine ⟨?_,hu.size.pull hk⟩
  filter_upwards [hk.tends.eventually hu.diff] with z hz
  exact hz.comp (f := fun p : P => (0,p)) z.2
    ((differentiableAt_const _).prodMk differentiableAt_id)

/-- The scalar Taylor coefficient of the final perturbed data map
inherits exponential accuracy in the full parameter disk. -/
theorem match_jet (h : Late s A) (hv : Tame s v) (hu : Rapid s A (fun i => u i - v i))
    (k : ℕ) {w : α → P → ℂ}
    (hw : ∀ᶠ z in (s.space P).l, (D (axis P))^[k] (v z.1) (0,z.2) = w z.1 z.2) :
    Rapid s A (fun i p => (D (axis P))^[k] (u i) (0,p) - w i p) := by
  have hf : Tame s u := ((hu.tame h).add hv).congr
    (.of_forall fun z => sub_add_cancel (u z.1 z.2) (v z.1 z.2))
  apply (hu.iterate h (axis P) k).trace.congr
  filter_upwards [hw,(line_over s P).tends.eventually hf.localFn,
    (line_over s P).tends.eventually hv.localFn] with z hz h₁ h₂
  exact (difference_jet (axis P) h₁ h₂ k).self_of_nhds.trans
    (congrArg (fun q => (D (axis P))^[k] (u z.1) (0,z.2) - q) hz)

theorem Tiny.over {X : Type*} [NormedAddCommGroup X] {p : α → X}
    (hp : Tiny s A p) (h : Late s A) :
    Over (s.space X) s (fun i => (i,p i)) := by
  refine ⟨tendsto_def.mpr ?_,fun _ => rfl⟩
  intro U hU
  obtain ⟨k,hk⟩ := Scale.uniform.mp (show ∀ᶠ z in (s.space X).l, z ∈ U from hU)
  show ∀ᶠ i in s.l, (i,p i) ∈ U
  filter_upwards [hk,hp.small h (k-1),s.enlarge k 2] with i hi h₁ h₂
  exact hi _ (by linarith [s.pos (k-1) i])

omit [NormedSpace ℂ P] [FiniteDimensional ℂ P] in
theorem slice {p : α → P} (hp : Tiny s A p) (h : Late s A) :
    Over (s.space (ℂ × P)) (s.space ℂ) (fun z => (z.1,z.2,p z.1)) := by
  refine ⟨tendsto_def.mpr ?_,fun _ => rfl⟩
  intro U hU
  obtain ⟨k,hk⟩ := Scale.uniform.mp (show ∀ᶠ z in (s.space (ℂ × P)).l, z ∈ U from hU)
  have hl : ∀ᶠ i in s.l, ‖p i‖ < s.size k i :=
    (hp.over h).tends.eventually (s.small P k)
  show ∀ᶠ z in (s.space ℂ).l, (z.1,z.2,p z.1) ∈ U
  filter_upwards [Scale.lift ℂ hk,Scale.lift ℂ hl,s.small ℂ k] with z hz hp' hx
  exact hz _ (by rwa [Prod.norm_def,max_lt_iff, and_iff_right hx])

omit [FiniteDimensional ℂ P] in
theorem Tame.slice {p : α → P} (hu : Tame s u) (hp : Tiny s A p) (h : Late s A) :
    Tame s (fun i x => u i (x,p i)) := by
  have hk := Bounds.slice hp h
  refine ⟨?_,hu.size.pull hk⟩
  filter_upwards [hk.tends.eventually hu.diff] with z hz
  exact hz.comp (f := fun x => (x,p z.1)) z.2
    (differentiableAt_id.prodMk (differentiableAt_const _))

end
end Tidal.Bounds
