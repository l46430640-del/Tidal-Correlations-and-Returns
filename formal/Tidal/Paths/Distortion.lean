import Tidal.Paths.Graph

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

/-- Relative changes on the compact strip reached by the curve. -/
def Distortion (J : Set Point) (K : ℝ) (F : Point → ℝ) :=
  ∀ p ∈ J, ∀ q ∈ J, F p-F q ≤ K*dist p q*F p

theorem regular {J : Set Point} (hj : IsCompact J) (hi : J.Nonempty)
    {F : Point → ℝ} (hf : ContDiff ℝ ∞ F) (hp : ∀ p, 0 < F p) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ K ≥ k, Distortion J K F := by
  obtain ⟨z,_,hz⟩ := hj.exists_isMinOn hi hf.continuous.continuousOn
  have hg : ContDiff ℝ 1 F := hf.of_le (by simp)
  obtain ⟨L,hL⟩ := hg.locallyLipschitz
    |>.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hj
  have hh := hp z
  refine ⟨L/F z,by positivity,?_⟩
  intro K hK p h₁ q h₂
  have hm : 0 ≤ K := le_trans (by positivity) hK
  have hu : (L:ℝ) ≤ K * F p :=
    ((div_le_iff₀ hh).mp hK).trans (mul_le_mul_of_nonneg_left (hz h₁) hm)
  rw [mul_right_comm]
  have hv := hL.dist_le_mul p h₁ q h₂
  rw [Real.dist_eq] at hv
  exact (le_abs_self _).trans (hv.trans
    (mul_le_mul_of_nonneg_right hu dist_nonneg))

def rectangle (A B : ℝ) (x : ℝ → ℝ) := (Icc A B) ×ˢ (x '' Icc A B)

structure Margin (s : Model) (A B M K L : ℝ) (x : ℝ → ℝ) : Prop where
  pos : 0 < K
  span : 1 ≤ K*(B-A)
  rate : 0 ≤ L
  size : L*(M+1) ≤ K
  light : Distortion (rectangle A B x) L (speed s)
  lapse : Distortion (rectangle A B x) L s.N

variable {s : Model}

theorem Graph.margin (h : Graph s A B M x τ) (hab : A < B) :
    ∃ K L, Margin s A B M K L x := by
  have hi := nonempty_Icc.mpr hab.le
  have hj : IsCompact (rectangle A B x) :=
    isCompact_Icc.prod (isCompact_Icc.image_of_continuousOn h.cont.1)
  have hz : (rectangle A B x).Nonempty := hi.prod (hi.image x)
  obtain ⟨u,hu,h₁⟩ := regular hj hz (Quadrature.sm_a s.solution.driven) (fun _ => a_pos ..)
  obtain ⟨v,_,h₂⟩ := regular hj hz s.smooth_N s.Npos
  let L := max u v
  let K := max (1/(B-A)) (L*(M+1))
  have hd := sub_pos.mpr hab
  refine ⟨K,L,lt_max_of_lt_left (by positivity),(div_le_iff₀ hd).mp (le_max_left ..),
    hu.trans (le_max_left ..),le_max_right ..,h₁ _ (le_max_left ..),h₂ _ (le_max_right ..)⟩

end
end Tidal.Paths
