import Tidal.Semicircle.Basis
import Tidal.Semicircle.Identities

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Semicircle
noncomputable section
open scoped NNReal

open Real Turn
variable {o : Orbit} {t u v x y c s a b η d H W θ : ℝ}

open Shadow Pulse
variable {w : Train} {i j : ℕ}

open Tidal.Frame Tides Expansion
variable {r : Polar} {p : Fin 8 → ℝ}

open Matrix

def phase (w : Train) (i : ℕ) (t θ : ℝ) : ℂ :=
  (↑(w.o.p (w.z i)/w.H i)*Tides.phase (pose w.o t θ))/2

def center (w : Train) (i : ℕ) := Panorama.major (Passage.ratio w i)

def Sharp (w : Train) (i : ℕ) (t c s η L : ℝ) :=
  ∀ θ m n,
    let z := phase w i t θ
    let a := center w i
    let scale := (lapse w.o t θ:ℂ)^2/(w.H i:ℂ)^2
    let F := express (c:ℂ) s (scale • Surge.observation w.o t θ)
    let B := express c s ((w.H i)⁻¹ • expansion (pose w.o t θ))
    ‖F m n-Matrix.diagonal (energies a z) m n‖ ≤ L*error η m n ∧
    |B m n-Matrix.diagonal (Prism.triple a z.re) m n| ≤ L*error η m n

theorem diagonal_model (w : Train) (i : ℕ) (t θ : ℝ) (hc : c^2+s^2 = 1) :
    light (model w i t θ c s) =
      Prism.back (c:ℂ) s (energies (center w i) (phase w i t θ)) ∧
    expansion (entries (model w i t θ c s)) =
      Prism.back c s (Prism.triple (center w i) (phase w i t θ).re) := by
  obtain ⟨h₁,h₂⟩ := measured w i
  rw [model,h₁,h₂,model_light hc,model_rate hc]
  refine ⟨rfl,?_⟩
  have hw : (phase w i t θ).re = w.o.p (w.z i)/w.H i * tilt (w.o.s t) θ/2 := by
    simp [phase,Tides.phase,pose]
  rw [hw]
  rfl

/-- A single pair of principal directions works around the whole circle.
The two diagonal blocks gain a second power of the wall ratio. -/
theorem uniform :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (w : Train) (i : ℕ) (t η : ℝ), Sector w i t η →
      ∃ c s, Principal w.o t c s ∧ Sharp w i t c s η L := by
  obtain ⟨L,hL,he⟩ := both
  refine ⟨9*L,by linarith only [hL],?_⟩
  intro w i t η h
  have ht := active h.time
  obtain ⟨c,s,hp⟩ := principal ht
  have hc : |c| ≤ 1 := (sq_le_one_iff_abs_le_one c).mp (by linarith only [hp.unit,sq_nonneg s])
  have hs : |s| ≤ 1 := (sq_le_one_iff_abs_le_one s).mp (by linarith only [hp.unit,sq_nonneg c])
  have hu : (c:ℂ)^2+(s:ℂ)^2 = 1 := by exact_mod_cast hp.unit
  refine ⟨c,s,hp,?_⟩
  intro θ m n
  have hh := he w i t η c s h hp θ
  obtain ⟨hf,hb⟩ := diagonal_model w i t θ hp.unit
  simp only [read_light (pose_valid ht θ) (lapse_pos ht θ),read_rate,hf,hb] at hh
  exact ⟨rotated (by simpa using hc) (by simpa using hs) hu (fun i j => (hh i j).1) m n,
    rotated hc hs hp.unit (fun i j => (hh i j).2) m n⟩

end
end Tidal.Semicircle
