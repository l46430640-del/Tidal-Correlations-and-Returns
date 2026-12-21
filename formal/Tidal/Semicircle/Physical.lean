import Tidal.Semicircle.Interval
import Tidal.Replica.Tides

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Semicircle
noncomputable section
open scoped NNReal

open Real Turn
variable {o : Orbit} {t u v x y c s a b η d H W θ : ℝ}

open Shadow Pulse
variable {w : Train} {i j : ℕ}

open Tidal.Frame Geometry Replica Matrix
open Axis
variable {g : Model} {e : Reference} {L : ℝ}

theorem units (hx : Copy g e t x) (H : ℝ) :
    let p := e.site t x
    let ℓ := g.N p*g.g.density p
    ((ℓ:ℂ)^2/(H:ℂ)^2) • g.physical p =
      ((e.ell t x:ℂ)^2/(H:ℂ)^2) • Surge.observation e.o t (e.angle x) ∧
    (g.g.density p/H) • Matrix.of (g.shape p) = H⁻¹ • Expansion.expansion (e.polar t x) := by
  dsimp only
  rw [hx.density,hx.physical,smul_smul]
  refine ⟨?_,?_⟩
  · have he : (e.ell t x:ℂ)^2 =
        (↑(g.N (e.site t x)*e.o.n t):ℂ)^2*(e.units g:ℂ)^2 := by
      rw [← hx.lapse,Complex.ofReal_mul _ (e.units g),mul_pow]
    rw [div_mul_eq_mul_div,← he]
    rfl
  ext m n
  simp only [Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,Expansion.expansion,
    g.shape_eq,hx.gamma]
  ring

theorem Sharp.physical (h : Sharp w i t c s η L) (ho : w.o = e.o) (hx : Copy g e t x)
    (m n : Fin 3) :
    let p := e.site t x
    let ℓ := g.N p*g.g.density p
    let z := phase w i t (e.angle x)
    let a := center w i
    let F := express (c:ℂ) s (((ℓ:ℂ)^2/(w.H i:ℂ)^2) • g.physical p)
    let B := express c s ((g.g.density p/w.H i) • Matrix.of (g.shape p))
    ‖F m n-Matrix.diagonal (energies a z) m n‖ ≤ L*error η m n ∧
    |B m n-Matrix.diagonal (Prism.triple a z.re) m n| ≤ L*error η m n := by
  dsimp only
  obtain ⟨h₁,h₂⟩ := units hx (w.H i)
  rw [h₁,h₂,Reference.ell,Reference.polar,← ho]
  exact h (e.angle x) m n

end
end Tidal.Semicircle
