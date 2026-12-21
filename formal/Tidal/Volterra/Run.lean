import Tidal.Volterra.Clock
import Tidal.Volterra.Family

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Volterra
noncomputable section
open scoped NNReal

open Real
open scoped ContDiff Classical
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {p : Trajectory P} {X : Trajectory E}
  {U : Set (P × E)} {f : P × E → E}


variable {z : E} {a : ℝ → P} {x y : ℝ → E} {r σ : ℝ → ℝ} {t : ℝ}

/-- An orbit on the original half-line, before compactifying its clock. -/
structure Runs (a : ℝ → P) (r : ℝ → ℝ) (U : Set (P × E)) (f : P × E → E)
    (z : E) (x : ℝ → E) : Prop where
  start : x 0 = z
  continuous : ContinuousOn x (Ici 0)
  inside : ∀ t ≥ 0, (a t,x t) ∈ U
  rate : ∀ t ≥ 0, HasDerivWithinAt x (r t • f (a t,x t)) (Ici t) t

theorem Runs.unique (h : Runs a r U f z x) (k : Runs a r U f z y)
    (ha : ContinuousOn a (Ici 0)) (hr : ContinuousOn r (Ici 0))
    (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) : EqOn x y (Ici 0) := by
  intro t ht
  let X := fun s => (a s,x s)
  let Y := fun s => (a s,y s)
  let K := X '' Icc 0 t ∪ Y '' Icc 0 t
  have hc : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn ((ha.prodMk h.continuous).mono Icc_subset_Ici_self)).union
      (isCompact_Icc.image_of_continuousOn ((ha.prodMk k.continuous).mono Icc_subset_Ici_self))
  have hs : K ⊆ U := by
    rintro _ (⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)
    · exact h.inside s hs.1
    exact k.inside s hs.1
  have hl : LocallyLipschitzOn K f := by
    intro v hv
    obtain ⟨L,S,hS,hL⟩ := ((hf.contDiffAt (hu.mem_nhds (hs hv))).of_le
      (show (1:WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
    exact ⟨L,S,mem_nhdsWithin_of_mem_nhds hS,hL⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hc
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn
    (hr.mono Icc_subset_Ici_self)
  let v := fun s w => r s • f (a s,w)
  let S := fun s => {w | (a s,w) ∈ K}
  have hv (s) (hs : s ∈ Ico 0 t) : LipschitzOnWith (C.toNNReal*L) (v s) (S s) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro w hw u hu
    unfold v
    rw [dist_eq_norm_sub,← smul_sub,norm_smul,NNReal.coe_mul,mul_assoc,dist_eq_norm_sub]
    refine mul_le_mul ((hC s (Ico_subset_Icc_self hs)).trans (Real.le_coe_toNNReal C)) ?_
      (norm_nonneg _) (by positivity)
    simpa [Prod.norm_def] using hL.norm_sub_le
      (show (a s,w) ∈ K from hw) (show (a s,u) ∈ K from hu)
  exact ODE_solution_unique_of_mem_Icc_right hv
    (h.continuous.mono Icc_subset_Ici_self) (fun _ h' => h.rate _ h'.1)
    (fun _ h' => .inl (mem_image_of_mem X (Ico_subset_Icc_self h')))
    (k.continuous.mono Icc_subset_Ici_self) (fun _ h' => k.rate _ h'.1)
    (fun _ h' => .inr (mem_image_of_mem Y (Ico_subset_Icc_self h')))
    (h.start.trans k.start.symm) (right_mem_Icc.mpr ht)

end
end Tidal.Volterra
