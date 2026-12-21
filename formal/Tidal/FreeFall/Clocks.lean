import Tidal.FreeFall.Copy

open Set Filter Topology Metric MeasureTheory
namespace Tidal.FreeFall
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot AreaWave
open Particle (Velocity acceleration)
open scoped ContDiff ENat Classical
variable {s : Model} {μ q : Plane} {p : Point} {h : Form} {ρ t x E d a b c D : ℝ}
  {γ : ℝ → Plane} {u : ℝ → Velocity} {r : Frame.Rates} {F : Scalar}

open Axis
variable {α : ℝ → ℝ} {v : Velocity}

open Replica
variable {z : Reference} {C τ : ℝ} {w : Turn.Orbit}

variable {f g : ℝ → ℝ}

theorem together (h : ∀ a ≥ 0, ∃ b, HasDerivAt f b a ∧ HasDerivAt g b a)
    (ht : 0 ≤ t) : f t-f 0 = g t-g 0 :=
  le_antisymm (Turn.deriv_compare ht fun a ha => by
    obtain ⟨b,hf,hg⟩ := h a ha.1; exact ⟨b,b,hf,hg,le_rfl⟩)
    (Turn.deriv_compare ht fun a ha => by
      obtain ⟨b,hf,hg⟩ := h a ha.1; exact ⟨b,b,hg,hf,le_rfl⟩)

theorem seconds (h : ∀ a ≥ 0, ∃ b, HasDerivAt (fun a => c*f (z.clock (a+d))) b a ∧
    HasDerivAt g b a) (hc : 0 < c) (hg : Tendsto g atTop (𝓝 E)) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) ∧
    ∀ a ≥ 0, c*Summits.remaining f (z.clock (a+d)) = E-g a := by
  have he : Tendsto f atTop (𝓝 ((E-g 0+c*f (z.clock (0+d)))/c)) := by
    apply Replica.Reference.transfer (r := z)
    apply Generic.unshift (t := d)
    apply (((hg.sub_const _).add_const _).div_const _).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
    rw [← together h ha,sub_add_cancel,mul_div_cancel_left₀ _ hc.ne']
    rfl
  simp only [Summits.remaining,he.limUnder_eq]
  refine ⟨he,fun a ha => ?_⟩
  rw [mul_sub,mul_div_cancel₀ _ hc.ne']
  linarith only [together h ha]

theorem once (h : Geodesic s α u) (hc : Copy s z t (α (z.clock t))) (ht : s.A ≤ z.clock t) :
    HasDerivAt (fun a => z.units s*elapsed s α u (z.clock a))
      (Particle.rate z.o (z.line α) (u ∘ z.clock) t) t := by
  apply (((h.delapsed ht).comp t (Reference.clock_diff hc.1)).const_mul _).congr_deriv
  change z.units s*(s.N (z.site t (α (z.clock t)))/(u (z.clock t)).G*z.o.n t) =
    z.ell t (α (z.clock t))/(u (z.clock t)).G
  rw [← hc.lapse]
  ring

end
end Tidal.FreeFall
