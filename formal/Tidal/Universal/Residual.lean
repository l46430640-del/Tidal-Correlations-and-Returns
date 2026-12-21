import Tidal.Universal.Both

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Universal
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot FreeFall
open scoped ContDiff ENat ENNReal Classical
variable {s r : Model} {μ q : Plane} {p : Point} {h : Form} {B t x E d a b c D κ θ P C : ℝ}
  {γ : ℝ → Plane} {α : ℝ → ℝ} {G W : World} {o : Turn.Orbit}
  {S J : Set ℝ} {m : Charge} {f : ℝ → ℝ}
open Arrivals

variable {ε L : ℝ} {k : ℕ} {V : Plane → Prop} {S₀ : Set ℝ}

variable {Y X Z : ℕ → World} {U I : ℕ → Set ℝ} {F : ℕ → ℝ → ℝ}
  {hX : ∀ n, Solution s.P (X n)} {hY : ∀ n, Solution s.P (Y n)}
  {δ M : ℕ → ℝ}

variable {f₀ : ℝ → ℝ} {K : Set ℝ} {ρ : ℝ} {n : ℕ}

theorem Rich.large (h : Rich s hY Z U x) (B : ℝ) :
    ∃ᶠ n in atTop, x ∈ U n ∧ B < Island.parameter (Y n) x := by
  let v := max 1 (B+2)
  have hv : 1 ≤ v := le_max_left ..
  refine (h 1 (fun _ => v) (fun _ => .inr hv) 1 one_pos).mono fun n hn => ?_
  have he : Sees (change s (hY n)) (Z n) (U n) 1 v x := hn 0
  obtain ⟨_,hu,hp⟩ := he.resolve_left fun hz => by linarith only [hz.1,hv]
  change |Island.parameter (Y n) x-v| < 1 at hp
  exact ⟨hu,by linarith only [(abs_lt.mp hp).1,show B+2 ≤ v from le_max_right ..]⟩

theorem null (h : Fits s hX hY Z U (fun _ => ∅) (fun _ => f) δ M) :
    volume {x ∈ Ico 0 s.P | Rich s hY Z U x} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h.standing] with x hx hp
  have he (n) : error δ n ≤ 1 := (min_le_right ..).trans
    (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  obtain ⟨n,⟨_,hn⟩,hh⟩ := ((hp.2.large (f x+1)).and_eventually (hx hp.1)).exists
  have ht : |Island.parameter (Y n) x - f x| < error δ n :=
    (hh.2 (notMem_empty _)).self_of_nhds.2
  linarith only [hn,(abs_lt.mp ht).2,he n]

/-- The same sequence has full length of terminating arcs in the
limit and a dense Gδ of zero length with all finite lists. -/
theorem Family.residual_set (h : Family s hX hY Z U) (hf : Request ∅ f) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      Fits s (X := X ∘ u) (Y := Y ∘ u) (fun j => hX (u j)) (fun j => hY (u j))
        (Z ∘ u) (U ∘ u) (fun _ => ∅) (fun _ => f) Prescription.tol 0 ∧
      (Tendsto (fun j => Marked.fraction s.P s.A s.K s.b s.g (U (u j))) atTop (𝓝 1) ∧
       Tendsto (fun j => Marked.fraction s.P s.A s.K s.b (Y (u j)) (U (u j))) atTop (𝓝 1)) ∧
      ∃ D : Set ℝ, IsGδ D ∧ closure D = Icc 0 s.P ∧ volume D = 0 ∧
        ∀ x ∈ D, Rich s (Y := Y ∘ u) (fun j => hY (u j)) (Z ∘ u) (U ∘ u) x := by
  obtain ⟨u,hu,hh,ha⟩ := h.both (I := fun _ => ∅) (F := fun _ => f)
    (fun _ => hf) Prescription.tol_pos 0
  obtain ⟨D,hg,hd,hp⟩ := eventually_residual.mp ha
  have hi : Ioo 0 s.P ⊆ Icc 0 s.P := Ioo_subset_Icc_self
  refine ⟨u,hu,hh,hh.full (fun k e hε => hu.tendsto_atTop.eventually (h.background k e hε))
    (.of_forall fun _ _ => .of_forall fun _ => notMem_empty _),
    Ioo 0 s.P ∩ D,isOpen_Ioo.isGδ.inter hg,?_,?_,fun x hx => hp x hx.2 (hi hx.1)⟩
  · refine le_antisymm (closure_minimal (inter_subset_left.trans hi) isClosed_Icc) ?_
    rw [← closure_Ioo s.period.ne]
    exact closure_minimal (fun x hx => isOpen_Ioo.inter_closure ⟨hx,hd x⟩) isClosed_closure
  refine measure_mono_null ?_ (null hh)
  exact fun x hx => ⟨Ioo_subset_Ico_self hx.1,hp x hx.2 (hi hx.1)⟩

end
end Tidal.Universal
