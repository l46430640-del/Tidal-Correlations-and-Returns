import Tidal.Returns.Threshold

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

def atCenter (s : Model) (r : Reference) (w : Train) (i : ℕ) (σ : Side) (x : ℝ) :=
  let p := r.site (Panorama.endpoint w i σ) x
  (s.scalar p).re/s.theta p^4

/-- The labels may drift independently at every visit. -/
def Approaches (s : Model) (r : Reference) (w : Train) (l : ℕ → ℕ) (σ : Side) (v : ℝ) :=
  ∀ δ > 0, ∀ X : ℕ → ℝ, (∀ᶠ n in atTop, δ ≤ |sin (r.angle (X n))|) →
    Tendsto (fun n => atCenter s r w (l n) σ (X n)) atTop (𝓝 v)

theorem center_limit (h : Represents r s.g) (hw : w.o = r.o)
    (hl : Tendsto l atTop atTop) (hu : Tendsto (fun n => Q w (l n)) atTop (𝓝 q))
    (σ : Side) : Approaches s r w l σ (kasnerStrength σ q) := by
  intro δ hd X hx
  obtain ⟨_,_,_,H,_,_,_,_,hc⟩ := centers h hw hd (q := 2) (by norm_num)
  have hk : Continuous (kasnerStrength σ) := by
    have hs : Continuous (σ.target (K := ℝ)) := by
      cases σ
      · exact continuous_id
      exact continuous_id.sub continuous_const
    exact (continuous_const.mul (Images.kasner.comp hs)).div_const _
  have hv := (hk.tendsto q).comp hu
  have hm := ((Panorama.tends w δ).comp hl).const_mul H
  rw [mul_zero] at hm
  have hv' := hm.add (tendsto_iff_dist_tendsto_zero.mp hv)
  rw [add_zero] at hv'
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hv'
  · filter_upwards [hl.eventually hc,hx] with n hn ha
    have he := (hn _ ha _ (Panorama.crossing w (l n)) σ).2.1
    rw [parameter_eq] at he
    refine (dist_triangle _ (kasnerStrength σ (Q w (l n))) _).trans
      (add_le_add_left ?_ _)
    rw [Real.dist_eq]
    exact he

end
end Tidal.Returns
