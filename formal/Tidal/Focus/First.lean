import Tidal.Focus.Displacement

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

variable {a b c d k z P t u₀ v₀ : ℝ} {x y r p q u v f g : V}
variable {F G : Field} {X : ℝ → V}
variable {s : Strip} {i j : I} {M : ℝ}
variable {U W Z Y : ℝ → V} {e j₀ : ℝ}

namespace Strip

theorem cancel (s : Strip) (x u v p : V) :
    s.a.onPath x * (v+p*u)+p*s.h.onPath x + s.force x u v p = 0 := by
  unfold force tilt
  ring

theorem Varies.action (h : s.Varies x e U X)
    (hu : ∀ᶠ l in 𝓝 (0:ℝ), HasDerivAt U (Y l) l)
    (hv : ∀ᶠ l in 𝓝 (0:ℝ), HasDerivAt W (Z l) l)
    (hp : s.Adjoint x (U 0) (W 0) p) :
    ∀ᶠ l in 𝓝 (0:ℝ), HasDerivAt (fun l => s.length (X l) (W l))
      (p 0 * (s.B (0,X l 0)*e) + total (s.work (X l) (U l) (W l) p (s.force x (U 0) (W 0) p)
        (Y l) (Z l) (s.shift X l))) l := by
  filter_upwards [h.shifted hu,h.changes,hv] with l hs hx hz
  apply (total_rate ((s.N.change hx).mul hz)).congr_deriv
  rw [← hs.2]
  exact add_boundary hp.rate hs.1 hp.finish rfl

theorem Varies.first (h : s.Varies x e U X)
    (hu : ∀ᶠ l in 𝓝 (0:ℝ), HasDerivAt U (Y l) l)
    (hv : ∀ᶠ l in 𝓝 (0:ℝ), HasDerivAt W (Z l) l)
    (hp : s.Adjoint x (U 0) (W 0) p) :
    HasDerivAt (fun l => s.length (X l) (W l))
      (p 0 * (s.B (0,x 0)*e) + total (s.N.onPath x*(Z 0+p*Y 0))) 0 := by
  apply (h.action hu hv hp).self_of_nhds.congr_deriv
  rw [work,h.initial,cancel,zero_mul,zero_add]

end Strip

end
end Tidal.Focus
