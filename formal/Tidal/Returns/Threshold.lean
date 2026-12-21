import Tidal.Returns.Centers
import Tidal.Latitude.Inverse

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State
open scoped ContDiff Classical
variable {x y : State} {a b t u A B K κ c θ P : ℝ} {f : ℝ → State} {o : Orbit}

open Weaver Quadrature Geometry Replica
variable {s : Model} {r : Reference} {F C T z : ℝ}

open Paths
variable {γ : Route} {R : ℝ → ℝ} {J D : Set ℝ}

open Passage Shadow
variable {w : Train} {i : ℕ} {d q δ j k : ℝ} {ψ : ℝ → ℝ}

open Tidal.Frame Panorama
variable {v m : ℝ}

open Zoom (Side)
variable {l : ℕ → ℕ} {σ : Side}

def kasnerStrength (σ : Side) (q : ℝ) := 8*Ranks.Kasner (σ.target q)/27

theorem golden_level (σ : Side) : kasnerStrength σ phi = 1/4 := by
  have hp := zero_lt_one.trans high_phi
  have he : phi^2 = 1+phi := by
    unfold phi
    linarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have hf : Ranks.Kasner (phi-1) = Ranks.Kasner phi := by
    rw [show phi-1 = 1/phi by rw [eq_div_iff hp.ne']; linarith only [he]]
    exact Latitude.symmetry hp
  have hi : 8*Ranks.Kasner phi/27 = 1/4 := by
    rw [Ranks.Kasner,show 1+phi*(1+phi) = 2*phi^2 by linarith only [he],← he]
    field_simp
    ring
  cases σ
  · exact hi
  change 8*Ranks.Kasner (phi-1)/27 = _
  rwa [hf]

theorem radical (u : ℝ) (hu : u^2 = 2) :
    8*(27*(2+u)^2/(4*(1+(2+u))^3))/27 = (76+12*u)/343 := by
  have hp : 0 < 1+(2+u) := by nlinarith only [hu]
  field_simp
  rw [pow_succ _ 2,show (1+(2+u))^2 = 11+6*u by linarith only [hu],
    show (2+u)^2 = 6+4*u by linarith only [hu]]
  have hc := congrArg (fun a => a*u) hu
  linarith only [hu,hc]

theorem thresholds (hq : q ∈ Icc 1 (√2)) :
    (76+12*√2)/343 ≤ kasnerStrength .incoming q ∧
    kasnerStrength .outgoing q ≤ (76-12*√2)/343 := by
  have hp := zero_lt_one.trans_le hq.1
  have he := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hh := sqrt_nonneg 2
  have h₁ := hq.1
  have h₂ := hq.2
  have hs : 0 < √2 := hp.trans_le h₂
  have hin : Ranks.Kasner (√2) ≤ Ranks.Kasner q := by
    rw [← show Ranks.Kasner (1/q) = Ranks.Kasner q from Latitude.symmetry hp,
      ← show Ranks.Kasner (1/√2) = Ranks.Kasner (√2) from Latitude.symmetry hs]
    exact Latitude.increasing.monotoneOn ⟨by positivity,(div_le_one hs).mpr (h₁.trans h₂)⟩
      ⟨by positivity,(div_le_one hp).mpr h₁⟩ (one_div_le_one_div_of_le hp h₂)
  have hout : Ranks.Kasner (q-1) ≤ Ranks.Kasner (√2-1) :=
    Latitude.increasing.monotoneOn ⟨by linarith,by nlinarith⟩ ⟨by linarith,by nlinarith⟩
      (by linarith)
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hin (by norm_num : (0:ℝ) ≤ 8)) (by norm_num : (0:ℝ) ≤ 27))
    rw [Ranks.Kasner,show √2*(1+√2) = 2+√2 by linarith only [he],radical _ he]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hout (by norm_num : (0:ℝ) ≤ 8)) (by norm_num : (0:ℝ) ≤ 27)) ?_
  rw [Ranks.Kasner,show (√2-1)*(1+(√2-1)) = 2+(-√2) by linarith only [he],
    radical _ (by rwa [neg_sq]),mul_neg,← sub_eq_add_neg]

end
end Tidal.Returns
