import Tidal.Prism.Window

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Aperture
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage Tides Panorama
open scoped Classical
variable {a : Train} {i j : ℕ} {t u v w x y b d c k θ δ : ℝ} {o : Orbit}

open scoped Matrix
variable {N r z s : ℂ}

/-- Polynomial traces. Only the dimensionless speed k and the oriented
phase z enter, even at k = 0. -/
def I (k z : ℂ) := 2*z^2*(3*(1-k*z)^2+(1-k^2))
def J (k z : ℂ) := 6*z^3*(1-k*z)*((1-k*z)^2-(1-k^2))
def value (k z : ℂ) := 6*J k z^2/I k z^3

theorem traces (hu : r^2+s^2 = 1) (hk : 4*N*(1-N) = (k:ℂ)^2) (z : ℂ) :
    let W := Prism.back r s (Prism.arc N k z)
    Matrix.trace (W^2) = I k z ∧ Matrix.trace (W^3) = J k z := by
  dsimp only
  rw [Prism.trace_back hu,Prism.trace_back hu]
  simp [Prism.arc,I,J]
  constructor
  · linear_combination -2*z^2*hk
  linear_combination (6*z^3-6*k*z^4)*hk

theorem axis {g : Zoom.Rotation} (hx : 1 < x) (hn : g.m.N = major x) (d : ℝ) :
    let P := Prism.image g (1/x) d
    let z := Prism.oriented d g.m.h g.m.z
    Prism.tsq P = I (↑(1/x:ℝ)) z ∧ Prism.tcu P = J (↑(1/x:ℝ)) z := by
  have hu : (g.c:ℂ)^2+(g.s:ℂ)^2 = 1 := by exact_mod_cast g.unit
  have hk : 4*(g.m.N:ℂ)*(1-g.m.N) = (↑(1/x:ℝ):ℂ)^2 := by
    rw [hn]
    exact_mod_cast Panorama.product hx
  dsimp only [Prism.tsq,Prism.tcu]
  rw [Prism.wave_image]
  exact traces hu hk _

theorem ends (hx : 1 < x) (σ : Zoom.Side) :
    value (↑(1/x:ℝ)) ↑(σ.sign:ℝ) = ↑(Ranks.Kasner (σ.target (parameter x))) := by
  have hh := Prism.zero_model hx σ (by norm_num : (1:ℝ)^2+(0:ℝ)^2 = 1)
  have hu : (↑(1:ℝ):ℂ)^2+(↑(0:ℝ):ℂ)^2 = 1 := by norm_num
  have hk : 4*(major x:ℂ)*(1-major x) = (↑(1/x:ℝ):ℂ)^2 := by exact_mod_cast Panorama.product hx
  obtain ⟨hl,hr⟩ := traces hu hk ↑(σ.sign:ℝ)
  dsimp only at hh
  rwa [special,hl,hr] at hh

theorem regular (hk : 0 ≤ k) (he : k ≤ 1) (hz : ‖z‖ = 1)
    (h : k < 1 ∨ z ≠ 1) : I k z ≠ 0 := by
  have h0 : z ≠ 0 := by intro he'; simp [he'] at hz
  have hu : z.re ≤ 1 := (Complex.re_le_norm _).trans hz.le
  have hr : 0 < (1-(k:ℂ)*z).re := by
    rw [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rcases he.eq_or_lt with rfl|hlt
    · rw [one_mul,sub_pos]
      refine hu.lt_of_ne fun h' => (h.resolve_left (lt_irrefl _)) ?_
      have hi := Complex.normSq_eq_norm_sq z
      rw [hz,Complex.normSq_apply,h'] at hi
      exact Complex.ext h' (show z.im = 0 by nlinarith)
    exact sub_pos.mpr ((mul_le_of_le_one_right hk hu).trans_lt hlt)
  refine mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 h0)) ?_
  generalize 1-(k:ℂ)*z = w at hr ⊢
  intro heq
  have hi := congrArg Complex.im heq
  have ha := congrArg Complex.re heq
  simp [sq,Complex.mul_re,Complex.mul_im] at hi ha
  have hw : w.im = 0 := by
    apply (mul_eq_zero.mp (show w.re*w.im = 0 by linarith only [hi])).resolve_left hr.ne'
  rw [hw] at ha
  nlinarith

end
end Tidal.Aperture
