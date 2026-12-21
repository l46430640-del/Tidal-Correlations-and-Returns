import Tidal.Snapshot.Observe
import Tidal.Semicircle.Sector

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Snapshot
noncomputable section
open scoped NNReal

open Real Tidal.Frame Tides
open scoped ComplexConjugate Classical
variable {k t u v w x y d θ σ ρ : ℝ} {z : ℂ} {M : Mat}

open Turn
variable {o : Orbit}

variable {K κ c α : ℝ}

open Geometry Quadrature Replica
variable {g f : Model} {q : Orbit} {T U : ℝ}

open Shadow Semicircle
variable {w : Train} {i : ℕ} {η : ℝ}

/-- The phase choice is immaterial for the ratio of transverse rates. -/
def estimate (M : Mat) :=
  let a := decode M
  let ρ := a.N+a.b
  ρ+√(ρ^2-1)

theorem shape (hc : Copy g (Returns.base o κ c θ) t x) :
    estimate (g.physical (Landing.clock o κ t,x)) = Semicircle.shape o t := by
  obtain ⟨_,σ,_,hd⟩ := polar_data hc
  have ht : o.a ≤ t := hc.1
  have he := Surge.positive ht
  have hh : (o.h t/√(o.e t))^2-1 = (o.h t^2-o.e t)/o.e t := by
    rw [div_pow,sq_sqrt he.le,sub_div,div_self he.ne']
  rw [estimate,hd]
  change (o.n t/√(o.e t)+(o.h t-o.n t)/√(o.e t))+√((o.n t/√(o.e t)+
    (o.h t-o.n t)/√(o.e t))^2-1) = _
  rw [← add_div,add_sub_cancel,hh,sqrt_div' _ he.le,Semicircle.shape,Semicircle.upper,Semicircle.gap]
  ring

theorem accuracy (hc : Copy g (Returns.base w.o κ c θ) t x) (h : Sector w i t η)
    (he : η < 1) :
    2*|log (estimate (g.physical (Landing.clock w.o κ t,x)))-log (Passage.Q w i)| ≤
      -log (1-η^2) := by
  rw [shape hc]
  exact h.clock he

end
end Tidal.Snapshot
