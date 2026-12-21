import Tidal.Soliton.Control

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Soliton
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {s : Scale α} {R : Submodule ℝ X} {e : X} {i : Bool} {a b : α → ℝ}
variable {p : Parameters α X}

theorem scale_identity {r n j L : ℂ} (hr : r ≠ 0) (hn : n ≠ 0) (hj : j ≠ 0)
    (hL : Complex.exp L ^ 2 = (j / (2 * n * r))^2) :
    Complex.exp (-2*L) * n⁻¹ ^ 2 * j ^ 2 = 4 * r^2 := by
  rw [neg_mul,Complex.exp_neg,two_mul,Complex.exp_add,← pow_two,hL]
  field_simp
  ring

theorem acceleration {r n j L ξ : ℂ} (h : Thin ξ)
    (hh : Complex.exp (-2*L) * n ^ 2 * j ^ 2 = 4 * r^2) :
    Complex.exp (-2*(L + roof ξ)) * n ^ 2 * j ^ 2 = r^2 - (r * tilt ξ)^2 := by
  rw [mul_add,Complex.exp_add,show Complex.exp (-2*L) * Complex.exp (-2*roof ξ) *
      n ^ 2 * j ^ 2 = Complex.exp (-2*roof ξ) * (Complex.exp (-2*L) * n ^ 2 * j ^ 2)
    by ring,hh]
  linear_combination -r^2 * h.identity

def acc (p : Parameters α X) (z : α × ℝ) (x : X) :=
  Complex.exp (-2*p.height z x) * Complex.exp (-p.l z.1 x)^2 * p.j z.1 x ^ 2

namespace Good
variable (q : Good B.base R p) (hT : Bounds.Bounded B.scale Prod.snd)
include q

theorem factor : ∀ᶠ z in (B.space X).l,
    Complex.exp (-2*p.ell z.1.1 z.2) * Complex.exp (-p.l z.1.1 z.2)^2 *
      p.j z.1.1 z.2 ^ 2 = 4 * p.r z.1.1 z.2 ^ 2 := by
  apply (B.fst.space X).tends.eventually (p := fun z =>
    Complex.exp (-2*p.ell z.1 z.2) * Complex.exp (-p.l z.1 z.2)^2 *
      p.j z.1 z.2 ^ 2 = 4 * p.r z.1 z.2 ^ 2)
  filter_upwards [q.square,(q.n.tame.apart q.na).ne,(q.r.tame.apart q.ra).ne,
    (q.j.tame.apart q.ja).ne] with z he hn hr hj
  rw [Parameters.l,Complex.exp_neg,Complex.exp_log hn]
  exact scale_identity hr hn hj he

theorem width_acc : ∀ᶠ z in (B.space X).l,
    p.width z.1.1 z.2 * acc p z.1 z.2 = p.flux z.1 z.2 := by
  have ho := (B.fst.space X).tends
  filter_upwards [ho.eventually (q.n.tame.apart q.na).ne,
    ho.eventually (q.j.tame.apart q.ja).ne] with z hn hj
  simp only [Parameters.width,acc,Parameters.flux,Parameters.l,Complex.exp_neg,Complex.exp_log hn]
  field_simp

include hT

theorem accel : ∀ᶠ z in (B.space X).l,
    acc p z.1 z.2 = p.r z.1.1 z.2^2 - p.speed z.1 z.2^2 := by
  filter_upwards [thin (q.phase hT),q.factor (B := B)] with z h he
  exact acceleration h he

theorem energy (i : Bool) (e : X) : ∀ᶠ z in (B.space X).l,
    Leg.energy (p.profile i e z.1 z.2) = p.r z.1.1 z.2^2 := by
  filter_upwards [q.accel hT] with z hz
  change p.speed z.1 z.2 ^ 2 + acc p z.1 z.2 = _
  rw [hz,add_sub_cancel]

theorem nonzero (i : Bool) (e : X) :
    Away B.scale (fun z => Leg.energy (p.profile i e z 0)) := by
  apply ((q.ra.mul q.ra).pull B.fst).congr
  filter_upwards [Scale.zero_mem (q.energy hT i e)] with z hz
  exact (pow_two _).symm.trans hz.symm

end Good

end
end Tidal.Soliton
