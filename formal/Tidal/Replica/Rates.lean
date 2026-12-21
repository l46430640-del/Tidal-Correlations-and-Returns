import Tidal.Replica.Units

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}

theorem normalize (q : Rates) {f : Rates} (hn : 0 < q.n) (he : Constraints q f) :
    Vacuum.scale q.n (Vacuum.form (2*q.w/q.n) (2*q.v/q.n) (2*q.g/q.n)
      (2*q.z/q.n) (2*q.p/q.n)) = q := by
  change _ = (⟨q.n,q.w,q.v,q.g,q.z,q.p,q.H,q.a⟩ : Rates)
  simp only [Vacuum.form,Vacuum.scale]
  congr 1 <;> field_simp <;> linarith only [he.energy,he.momentum]

namespace Copy
variable (h : Copy s r t x)
include h

theorem components :
    let q := (r.polar t x).rates
    let z := r.site t x
    AreaWave.w s.g.v z = 2*q.w/q.n ∧ AreaWave.y s.g.v z = 2*q.g/q.n ∧
    AreaWave.u s.g.v z = 2*q.v/q.n ∧ AreaWave.z s.g.v z = 2*q.z/q.n ∧
    s.D z = 2*q.p/q.n := by
  have hv := h.state
  unfold Meridian.image at hv
  obtain ⟨hw,hy,hu,hz⟩ := Moor.unpack (v := Evolve.row s.g.v (r.clock t)) (x := x) hv
  let z := r.site t x
  have hw' : AreaWave.w s.g.v z = _ := hw
  have hy' : AreaWave.y s.g.v z = _ := hy
  have hu' : AreaWave.u s.g.v z = _ := hu
  have hz' : AreaWave.z s.g.v z = _ := hz
  simp only [hw',hy',hu',hz',z,h.twist,Reference.polar,pose,Polar.rates]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

theorem rates : Vacuum.scale (r.o.n t) (s.rates (r.site t x)) = (r.polar t x).rates := by
  obtain ⟨hw,hy,hu,hz,hd⟩ := h.components
  simp only [Model.rates,hw,hy,hu,hz,hd]
  exact normalize (r.polar t x).rates (r.o.npos h.1)
    (Polar.constraints (pose_valid h.1 (r.angle x)))

theorem gamma (i j k : Axis) :
    Frame.gamma (r.polar t x).rates i j k = r.o.n t*s.connection (r.site t x) i j k := by
  rw [← h.rates,Vacuum.scale_connection,s.connection_eq]

theorem sum : tr (r.polar t x).rates = r.o.n t*s.sum (r.site t x) := by
  rw [← h.rates,s.sum_eq,tr,tr,Vacuum.scale]
  ring

theorem expansion :
    s.theta (r.site t x) = r.units s*(tr (r.polar t x).rates/r.ell t x) := by
  have := r.positive s
  have hn := r.o.npos h.1
  rw [Model.theta,h.sum,← h.lapse]
  field_simp

theorem shape (i j : Fin 3) : s.pi (r.site t x) i j =
    -Frame.gamma (r.polar t x).rates (space i) Axis.O (space j)/tr (r.polar t x).rates := by
  have hn := r.o.npos h.1
  rw [Model.pi,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,s.shape_eq,h.gamma,h.sum]
  field_simp


end Copy

end
end Tidal.Replica
