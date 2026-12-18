import Tidal.Weaver.Directions

open Set Filter Topology Real
namespace Tidal.Weaver
noncomputable section
open Tidal.Domain
open scoped ContDiff Classical

open Tidal.Weaver.Metric
variable {g : Metric} {p : Point}
namespace Development
variable (s : Cylinder g) (hp : 0 < p.1)
include s hp

omit s hp in
theorem Tr (p : Point) : Along p (time p) Prod.fst (-p.1) := Along.radius p (time p)

omit s hp in
theorem Xr (g : Metric) (p : Point) : Along p (side g p) Prod.fst 0 := Along.radius p (side g p)

theorem TU : Along p (time p) g.U (g.w p/2) :=
  (temporal (s.U.d hp)).eq (by unfold w; ring)

theorem XU : Along p (side g p) g.U (g.y p/2) :=
  (spatial (s.U.d hp) g).eq (by unfold y; ring)

theorem TY : Along p (time p) g.Y (g.w p*g.Y p) :=
  ((s.TU hp).scale 2).exp.eq (by unfold Y; ring)

theorem XY : Along p (side g p) g.Y (g.y p*g.Y p) :=
  ((s.XU hp).scale 2).exp.eq (by unfold Y; ring)

theorem TA : Along p (time p) g.A (p.1*g.F p*g.u p) :=
  (temporal (s.A.d hp)).eq (by
    have := g.Ypos p
    unfold F u
    field_simp)

theorem XA : Along p (side g p) g.A (p.1*g.F p*g.z p) :=
  (spatial (s.A.d hp) g).eq (by
    have := g.Ypos p
    unfold F z
    field_simp)

theorem Tα : Along p (time p) g.α (g.m p^2*g.D p^2) :=
  (temporal (s.α.d hp)).eq (by
    rw [(s.equations hp).α,g.Dsq hp,s.msq hp]
    field_simp)

theorem Tm : Along p (time p) g.m (g.d p*g.m p) :=
  ((s.Tα hp).sqrt (s.equations hp).positive).eq (by
    change _/(2*g.m p) = _
    have := s.mpos hp
    unfold d
    field_simp)

theorem Xm : Along p (side g p) g.m (p.1*ang g.α p/2) :=
  ((spatial (s.α.d hp) g).sqrt (s.equations hp).positive).eq (by
    change _/(2*g.m p) = _
    have := s.mpos hp
    field_simp)

theorem Tβ : Along p (time p) g.β ((g.D p^2-g.E p)/4) :=
  (temporal (s.β.d hp)).eq (by
    rw [(s.equations hp).β,g.Dsq hp]
    simp only [h,E,w,u,y,z,g.Ysq]
    change -p.1*(g.m p*p.1*((rad g.U p)^2/g.m p + g.m p*(ang g.U p)^2 +
      g.Y p^2/(4*p.1^2)*((rad g.A p)^2/g.m p + g.m p*(ang g.A p)^2)) - _) = _
    have := s.mpos hp
    field_simp
    ring)

theorem Xβ : Along p (side g p) g.β (-g.J p/2) :=
  (spatial (s.β.d hp) g).eq (by
    rw [(s.equations hp).constraint,g.Ysq]
    unfold J w u y z
    field_simp
    ring)

theorem TD : Along p (time p) g.D ((1+(g.D p^2-g.E p)/4)*g.D p) :=
  ((s.Tβ hp).exp.div (Tr p) hp.ne').eq (by unfold D; field_simp; ring)

theorem XD : Along p (side g p) g.D (-g.J p/2*g.D p) :=
  ((s.Xβ hp).exp.div (Xr g p) hp.ne').eq (by unfold D; field_simp; ring)

theorem Tφ : Along p (time p) g.φ ((2-g.E p/2-g.d p)*g.φ p) :=
  (((s.TD hp).div (s.Tm hp) (s.mpos hp).ne').sq).eq (by
    have := s.mpos hp
    unfold φ d
    field_simp
    ring)

theorem TF : Along p (time p) g.F (-g.w p*g.F p) :=
  ((Along.const p (time p) 1).div (s.TY hp) (g.Ypos p).ne').eq (by
    have := g.Ypos p
    unfold F
    field_simp
    ring)

theorem TH : Along p (time p) g.H (g.φ p*g.m p) :=
  (temporal (s.H.d hp)).eq (by
    rw [(s.equations hp).H,g.Dsq hp]
    change -p.1*(_/(g.m p*p.1^3)) = _
    have := s.mpos hp
    unfold φ
    field_simp)

theorem TG : Along p (time p) g.G (-g.A p*g.φ p*g.m p) :=
  (temporal (s.G.d hp)).eq (by
    rw [(s.equations hp).G]
    linear_combination -g.A p*(temporal (s.H.d hp)).unique (s.TH hp))

end Development

end
end Tidal.Weaver
