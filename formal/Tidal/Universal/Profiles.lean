import Tidal.Universal.Mesh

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

/-- Branches agree on the good set. Terminal values there are close. -/
structure Near (S₀ : Set ℝ) (f₀ : ℝ → ℝ) (S : Set ℝ) (f : ℝ → ℝ) (ε x : ℝ) : Prop where
  same : x ∈ S₀ ↔ x ∈ S
  value : x ∉ S → |f₀ x - f x| < ε

def keep (g : ℝ → ℝ) := {x | g x < 1/2}
def target (g : ℝ → ℝ) (x : ℝ) := max 1 (g x)

theorem near (hf : Request S f) {g : ℝ → ℝ}
    (h : |g x - Prescription.tag S f x| < min (1/2) ε) :
    Near (keep g) (target g) S f ε x := by
  rw [lt_min_iff,abs_lt,abs_lt] at h
  by_cases hx : x ∈ S
  · rw [show Prescription.tag S f x = 0 by simp [Prescription.tag,hx],sub_zero] at h
    exact ⟨iff_of_true h.1.2 hx,fun h' => (h' hx).elim⟩
  rw [show Prescription.tag S f x = f x by simp [Prescription.tag,hx]] at h
  have hh := hf.ordered x
  refine ⟨iff_of_false (show ¬g x < 1/2 by linarith only [h.1,hh]) hx,fun _ => ?_⟩
  unfold target
  rw [abs_lt]
  rcases le_total 1 (g x) with hg|hg
  · rw [max_eq_right hg]
    exact h.2
  rw [max_eq_left hg]
  constructor <;> linarith only [h.2,hg,hh]

def Recurrent (P : ℝ) (I : ℕ → Set ℝ) (F : ℕ → ℝ → ℝ) :=
  ∀ S f, Request S f → ∀ J, IsClosed J → ContinuousOn (Prescription.tag S f) J →
  ∀ ε ρ : ℝ, 0 < ε → 0 < ρ → ∀ k : ℕ, ∃ n ≥ k, ∃ K : Set ℝ,
    J ∩ Ico 0 P ⊆ K ∧ volume (Ico 0 P \ K) ≤ ENNReal.ofReal ρ ∧ ∀ x ∈ K, Near (I n) (F n) S f ε x

theorem recurrent (hp : 0 < P) : ∃ I F, (∀ n, Request (I n) (F n)) ∧ Recurrent P I F := by
  obtain ⟨w,hw⟩ := catalogue
  refine ⟨fun n => keep (trace P (w n)),fun n => target (trace P (w n)),fun n => ?_,?_⟩
  · have hm := measured P (w n)
    exact ⟨(measurableSet_lt hm measurable_const).nullMeasurableSet,
      (measurable_const.max hm).aemeasurable,fun _ => le_max_left ..⟩
  intro S f hf J hJ hj ε ρ hε hρ k
  obtain ⟨K,_,hc,hu,hv⟩ := Prescription.almost (measurableSet_Ico.diff hJ.measurableSet)
    ((measure_mono sdiff_subset).trans_lt (measure_Ico_lt_top (a := 0) (b := P))).ne
    hf.tag.measurable (ENNReal.ofReal_pos.mpr hρ).ne'
  let H := K ∪ (J ∩ Icc 0 P)
  have hh : IsCompact H := hc.union (isCompact_Icc.inter_left hJ)
  have hm : ContinuousOn (Prescription.tag S f) H :=
    hu.union_of_isClosed (hj.mono inter_subset_left) hc.isClosed (hJ.inter isClosed_Icc)
  obtain ⟨u,ha⟩ := approximate hp hh hm (lt_min (show (0:ℝ) < 1/2 by norm_num) hε)
  obtain ⟨n,hn,he⟩ := hw u k
  have hi : J ∩ Ico 0 P ⊆ H ∩ Ico 0 P :=
    fun _ hx => ⟨.inr ⟨hx.1,Ico_subset_Icc_self hx.2⟩,hx.2⟩
  refine ⟨n,hn,H ∩ Ico 0 P,hi,(measure_mono ?_).trans hv,fun x hx => ?_⟩
  · exact fun x hx => ⟨⟨hx.1,fun h => hx.2 (hi ⟨h,hx.1⟩)⟩,fun h => hx.2 ⟨.inl h,hx.1⟩⟩
  exact near hf (g := trace P (w n)) (by rw [he]; exact ha x hx)

end
end Tidal.Universal
