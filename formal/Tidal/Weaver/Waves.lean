import Tidal.Weaver.Lapse

open Set Filter Topology Real
namespace Tidal.Weaver
noncomputable section
open Tidal.Domain
open scoped ContDiff Classical

def X (g : Metric) (f : Scalar) (p : Point) := p.1*g.m p*ang f p

open Tidal.Weaver.Metric
variable {g : Metric} {p : Point}
namespace Development
variable (s : Cylinder g) (hp : 0 < p.1)
include s hp

theorem Xw : Along p (side g p) g.w (X g g.w p) :=
  spatial ((s.smooth_w hp).differentiableAt (by simp)) _

theorem Xu : Along p (side g p) g.u (X g g.u p) :=
  spatial ((s.smooth_u hp).differentiableAt (by simp)) _

theorem Xy : Along p (side g p) g.y (X g g.y p) :=
  spatial ((s.smooth_y hp).differentiableAt (by simp)) _

theorem Xz : Along p (side g p) g.z (X g g.z p) :=
  spatial ((s.smooth_z hp).differentiableAt (by simp)) _

theorem rα : rad g.α p = -g.m p^2*g.D p^2/p.1 := by
  have he := (temporal (s.α.d hp)).unique (s.Tα hp)
  field_simp
  linarith only [he]

theorem Tw : Along p (time p) g.w
    (X g g.y p + g.d p*g.w p + g.u p^2-g.z p^2) := by
  have hy := ((((Xr g p).scale 2).mul (s.Xm hp)).mul
    (spatial ((s.U.partial (0,1)).d hp) g))
  apply (((Tr p).scale (-2)).mul (temporal ((s.U.partial (1,0)).d hp))).eq
  rw [(s.Xy hp).unique hy]
  unfold w u z d
  have hm := s.mpos hp
  rw [show rad (diff (1,0) g.U) p = _ from sub_eq_iff_eq_add.mp (s.equations hp).U,
    s.rα hp,← s.msq hp,g.Ysq]
  unfold ang
  field_simp
  ring

theorem Tu : Along p (time p) g.u
    (X g g.z p + g.d p*g.u p - (1+g.w p)*g.u p + g.y p*g.z p) := by
  have hz := (((s.XY hp).mul (s.Xm hp)).mul (spatial ((s.A.partial (0,1)).d hp) g))
  apply ((s.TY hp).neg.mul (temporal ((s.A.partial (1,0)).d hp))).eq
  rw [(s.Xz hp).unique hz]
  unfold w u y z d
  have hm := s.mpos hp
  rw [show rad (diff (1,0) g.A) p = _ from sub_eq_iff_eq_add.mp (s.equations hp).A,
    s.rα hp,← s.msq hp]
  unfold ang
  field_simp
  ring

theorem Ty : Along p (time p) g.y
    (X g g.w p + g.d p*g.y p - g.y p) := by
  have hw := ((Xr g p).scale (-2)).mul (spatial ((s.U.partial (1,0)).d hp) g)
  apply ((((Tr p).scale 2).mul (s.Tm hp)).mul (temporal ((s.U.partial (0,1)).d hp))).eq
  rw [(s.Xw hp).unique hw]
  unfold y ang rad
  rw [mixed (s.U.smooth hp) (1,0) (0,1)]
  ring

theorem Tz : Along p (time p) g.z
    (X g g.u p + g.d p*g.z p + g.w p*g.z p - g.y p*g.u p) := by
  have hu := (s.XY hp).neg.mul (spatial ((s.A.partial (1,0)).d hp) g)
  apply (((s.TY hp).mul (s.Tm hp)).mul (temporal ((s.A.partial (0,1)).d hp))).eq
  rw [(s.Xu hp).unique hu]
  unfold y z u ang rad
  rw [mixed (s.A.smooth hp) (1,0) (0,1)]
  ring

end Development

end
end Tidal.Weaver
