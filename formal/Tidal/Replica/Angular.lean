import Tidal.Replica.Rates

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}

def coeff (s : Model) (p : Weaver.Point) (i j k : Axis) :=
  gamma (s.rates p) i j k/s.N p

theorem tangential (s : Model) (p : Weaver.Point) (i j k : Axis) :
    Along p (s.transverse p) (fun q => coeff s q i j k)
      (gamma (s.jet p).b i j k/s.N p) := by
  have hn := s.Npos p
  apply ((s.side_slope p i j k).div (s.XN p) hn.ne').eq
  field_simp
  ring

namespace Copy
variable (h : Copy s r t x)
include h

theorem coefficient (i j k : Axis) :
    coeff s (r.site t x) i j k =
      r.units s*(Frame.gamma (r.polar t x).rates i j k/r.ell t x) := by
  have := r.positive s
  have hn := r.o.npos h.1
  rw [h.gamma,← h.lapse,coeff,s.connection_eq]
  field_simp

theorem along (u : ℝ) :
    Weaver.line (r.site t x) (s.transverse (r.site t x)) (r.o.n t*u) =
      r.site t (x+exp (-r.clock t)*u) := by
  have hn := r.o.npos h.1
  rw [Model.transverse,h.speed]
  simp only [Weaver.line,Reference.site,mul_zero,add_zero,Prod.mk.injEq,true_and,add_right_inj]
  field_simp

theorem angular (i j k : Axis) :
    Frame.gamma (r.polar t x).jet.b i j k =
      r.o.n t^2*Frame.gamma (s.jet (r.site t x)).b i j k := by
  let p := r.site t x
  let α := fun u => x+exp (-r.clock t)*u
  let f := fun u => coeff s (Weaver.line p (s.transverse p) u) i j k
  let q := fun u => Frame.line r.o t (r.angle x) u
  have hf : HasDerivAt f (Frame.gamma (s.jet p).b i j k/s.N p) 0 := tangential s p i j k
  have hg : HasDerivAt (fun u => r.o.n t*u) (r.o.n t) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul (r.o.n t)
  have hl := (show HasDerivAt f (Frame.gamma (s.jet p).b i j k/s.N p)
    (r.o.n t*0) by rw [mul_zero]; exact hf).comp 0 hg
  have he : (f ∘ (fun u => r.o.n t*u)) =ᶠ[𝓝 0] fun u =>
      r.units s*(Frame.gamma (pose r.o t (q u)).rates i j k/Frame.lapse r.o t (q u)) := by
    have hc : Tendsto α (𝓝 0) (𝓝 x) := by
      simpa [α] using (show Continuous α by unfold α; fun_prop).tendsto 0
    filter_upwards [hc.eventually h.near] with u hu
    have ha : q u = r.angle (α u) := by
      dsimp only [q,α,Frame.line,Reference.angle]
      rw [← Meridian.area h.1 r.κ,Reference.clock]
      ring
    rw [Function.comp_apply,ha]
    change coeff s (Weaver.line (r.site t x) _ _) _ _ _ = _
    rw [h.along]
    exact hu.coefficient i j k
  have hb := hl.unique (((space_connection h.1 (r.angle x) i j k).const_mul
    (r.units s)).congr_of_eventuallyEq he)
  change Frame.gamma (s.jet (r.site t x)).b i j k/s.N (r.site t x)*r.o.n t =
    r.units s*(Frame.gamma (r.polar t x).jet.b i j k/r.ell t x) at hb
  have := r.positive s
  have hn := r.o.npos h.1
  have hlp := s.Npos (r.site t x)
  rw [← h.lapse] at hb
  field_simp at hb
  linarith only [hb]


end Copy

end
end Tidal.Replica
