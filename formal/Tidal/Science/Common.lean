import Tidal.Science.Conclusions
import Tidal.Science.Instant

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse MeasureTheory Instant Particle Tides
open scoped Classical

/-! One set of directions works simultaneously for the full
amplitude family. No intersection over exceptional sets depending
on the perturbed geometry is needed. -/

open Selection

def oblique (v : Velocity) := v.x ≠ 0 ∨ v.y ≠ 0

theorem moving_all {o : Orbit} (h : o.a = 0) (c x : ℝ) {v : Velocity} (hv : oblique v) :
    moving o c x v := by
  by_cases hx : v.x = 0
  · right; left
    change Particle.second o c 0 x v ≠ 0
    simp only [Particle.second,Particle.first,hx,mul_zero,add_zero]
    exact mul_ne_zero (Frame.V_pos h.le x).ne' (hv.resolve_left (not_not.mpr hx))
  exact .inl (mul_ne_zero (Frame.U_pos o 0 x).ne' hx)

namespace Logbook
variable {A C x : ℝ} (b : Logbook A C x)

def optics := b.clocks ∧ b.power b.w.bit ∧ b.power b.w.hit

theorem oblique_optics (h : oblique b.start) : b.optics :=
  b.predict (moving_all b.geodesic.zero 0 _ h)

end Logbook

namespace Experiment
variable {δ d C σ l c x y : ℝ} {u : Flux.Base} {D : Set ℝ}
  {v w : Velocity} (e : Experiment δ d C σ l c u D)

theorem instruments (hx : x ∈ Data.first d) (hy : y ∈ Data.second d)
    (hv : v.unit) (hw : w.unit) (hv' : oblique v) (hw' : oblique w) :
    ∃ (b : Logbook (u 0) C (Selection.record u l)) (r : ∀ ε, Logbook (u 0) C (phases u l D ε)),
      e.Printed b r ∧ b.θ 0 = x ∧ b.start = v ∧ b.optics ∧
      ∀ ε, (r ε).θ 0 = y ∧ (r ε).start = w ∧ (r ε).optics := by
  obtain ⟨b,r,h,ht,hs,hr⟩ := e.observe hx hy hv hw
  exact ⟨b,r,h,ht,hs,b.oblique_optics (hs.symm ▸ hv'),fun ε =>
    ⟨(hr ε).1,(hr ε).2,(r ε).oblique_optics ((hr ε).2.symm ▸ hw')⟩⟩

end Experiment

end
end Tidal.Letter
