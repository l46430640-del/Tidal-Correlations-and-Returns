import Tidal.Returns.Maximum
import Tidal.Records.Exposure
import Tidal.Prism.Intensity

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
variable {G H L D : ℝ}

def Centers (s : Model) (r : Reference) (w : Train) (i : ℕ) (q δ C D L H : ℝ) :=
  ∀ x, δ ≤ |sin (r.angle x)| → ∀ m, Estimate w i m → ∀ σ : Side,
    let p := r.site (Panorama.endpoint w i σ) x
    let ε := tolerance w i δ
    Prism.Matched (s.pi p) (Prism.powers σ (parameter m)) (3*(L*ε)) ∧
    |(s.scalar p).re/s.theta p^4-8*Ranks.Kasner (σ.target (parameter m))/27| ≤ H*ε ∧
    (σ = .incoming ∨ q ≤ parameter m → Prism.Readings (s.index p)
      (Optics.balance (s.physical p)) m (C*ε) (D*ε^2) σ)

theorem centers (h : Represents r s.g) (hw : w.o = r.o) (hd : 0 < δ) (hq : 1 < q) :
    ∃ C D L H : ℝ, 1 ≤ C ∧ 0 < D ∧ 1 ≤ L ∧ 1 ≤ H ∧
      ∀ᶠ i in atTop, Centers s r w i q δ C D L H := by
  have hh := sub_pos.mpr hq
  let d := min 1 ((q-1)^2/(1+q^2))
  have hp : 0 < d := by unfold d; positivity
  obtain ⟨C,D,L,hC,hD,hL,he⟩ := Replica.ends w hw s hd hp
  obtain ⟨H,hH,hf⟩ := Prism.intensity_law w hd
  refine ⟨C,D,L,H,hC,hD,hL,hH,?_⟩
  filter_upwards [bands w,he,hf] with i hi hm hl x hx m hv σ
  have ha : r.o.a ≤ Panorama.endpoint w i σ := by
    rw [← hw]
    cases σ
    · exact hi.left.1.active
    exact hi.right.1.active
  have hc := copy h ha x
  obtain ⟨hu,hs⟩ := hm _ _ hx hv σ hc
  refine ⟨hu,?_,fun hσ => hs ?_⟩
  · have hb := hl _ _ hx hv σ
    rw [hw] at hb
    change |Records.intensity s (fun _ => x) (r.clock (Panorama.endpoint w i σ)) - _| ≤ _
    rw [Records.strength (γ := fun _ => x) hc]
    exact hb
  cases σ
  · exact (min_le_left ..).trans (entrance hv.large)
  exact (min_le_right ..).trans (departure hv.large hq (hσ.resolve_left (by simp)))

end
end Tidal.Returns
