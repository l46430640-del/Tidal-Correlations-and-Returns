import Tidal.Vacuum.Rates

open Set Filter Topology Real
namespace Tidal.Vacuum
noncomputable section
open Tidal.Frame Tidal.Domain Tidal.Weaver
open scoped Classical ContDiff

/-! Differentiate all coefficients of the connection, including the
logarithmic lapse derivative. Work along a line with a fixed tangent. -/

variable {g : Weaver.Metric} {p v : Point} {f : Rates} {c : ℝ}

structure Slope (g : Weaver.Metric) (p v : Point) (f : Rates) (c : ℝ) : Prop where
  n : Along p v (fun q => (rates g q).n) (f.n+c*(rates g p).n)
  w : Along p v (fun q => (rates g q).w) (f.w+c*(rates g p).w)
  u : Along p v (fun q => (rates g q).v) (f.v+c*(rates g p).v)
  y : Along p v (fun q => (rates g q).g) (f.g+c*(rates g p).g)
  z : Along p v (fun q => (rates g q).z) (f.z+c*(rates g p).z)
  D : Along p v (fun q => (rates g q).p) (f.p+c*(rates g p).p)
  H : Along p v (fun q => (rates g q).H) (f.H+c*(rates g p).H)
  a : Along p v (fun q => (rates g q).a) (f.a+c*(rates g p).a)

theorem slope {w u y z D : ℝ} (hw : Along p v g.w w) (hu : Along p v g.u u)
    (hy : Along p v g.y y) (hz : Along p v g.z z) (hd : Along p v g.D D) (c : ℝ) :
    Slope g p v (variation (rates g p) w u y z D c) c := by
  constructor
  · apply (Along.const p v 1).eq
    simp [variation,rates,form]
  · apply (hw.divConst 2).eq; simp [variation]
  · apply (hu.divConst 2).eq; simp [variation]
  · apply (hy.divConst 2).eq; simp [variation]
  · apply (hz.divConst 2).eq; simp [variation]
  · apply (hd.divConst 2).eq; simp [variation]
  · apply ((Along.const p v 1).add
      (((((hw.sq.add hu.sq).add hy.sq).add hz.sq).add hd.sq).divConst 4)).eq
    simp only [variation,rates,form]
    ring
  · apply (((((hw.mul hy).add (hu.mul hz)).add hy).neg).divConst 2).eq
    simp only [variation,rates,form]
    ring

theorem Slope.connection (h : Slope g p v f c) (i j k : Axis) :
    Along p v (fun q => gamma (rates g q) i j k)
      (gamma f i j k+c*gamma (rates g p) i j k) := by
  have ht := h.n.sub (h.H.add h.w)
  cases i <;> cases j <;> cases k <;> simp only [gamma,tr] <;>
    first | exact h.n | exact h.w | exact h.u | exact h.y | exact h.z | exact h.D |
      exact h.a | exact h.u.neg.eq (by ring) | exact h.y.neg.eq (by ring) |
      exact h.z.neg.eq (by ring) | exact h.D.neg.eq (by ring) |
      exact (h.n.add h.w).neg.eq (by ring) | exact ht.eq (by ring) |
      exact (Along.const p v 0).eq (by ring)

theorem time_slope (s : Cylinder g) (hp : 0 < p.1) :
    Slope g p (time p) (jet g p).t (g.d p-tr (rates g p)) :=
  slope (s.Tw hp) (s.Tu hp) (s.Ty hp) (s.Tz hp) (s.TD hp) _

theorem side_slope (s : Cylinder g) (hp : 0 < p.1) :
    Slope g p (side g p) (jet g p).b (rates g p).a :=
  slope (s.Xw hp) (s.Xu hp) (s.Xy hp) (s.Xz hp) (s.XD hp) _

theorem balance (s : Cylinder g) (hp : 0 < p.1) :
    Along p (time p) (fun q => (rates g q).H/g.m q)
      ((Weaver.X g g.J p - (g.u p^2+g.y p^2))/(2*g.m p)) := by
  have he := (((s.Xw hp).mul (s.Xy hp)).add ((s.Xu hp).mul (s.Xz hp)))
  have hJ : DifferentiableAt ℝ g.J p :=
    (((s.smooth_w hp).mul (s.smooth_y hp)).add
      ((s.smooth_u hp).mul (s.smooth_z hp))).differentiableAt (by simp)
  apply ((time_slope s hp).H.div (s.Tm hp) (s.mpos hp).ne').eq
  rw [show Weaver.X g g.J p = _ from (spatial hJ g).unique he]
  have := s.mpos hp
  simp only [jet,rates,full,variation,tr,form,Weaver.Metric.d]
  field_simp
  ring

end
end Tidal.Vacuum
