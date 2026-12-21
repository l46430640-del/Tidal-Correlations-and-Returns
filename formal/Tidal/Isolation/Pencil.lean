import Tidal.Isolation.Critical
import Tidal.Circuit.Positive

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Isolation
noncomputable section
open scoped NNReal

open scoped Classical ContDiff
open Volterra
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Real Turn Turn.State Tidal.Frame Particle Tides
variable {o : Orbit} {γ : ℝ → ℝ} {u : ℝ → Velocity} {t : ℝ}

abbrev Regular {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℝ → A) :=
  ContDiffOn ℝ ω f (Ici 0)

structure Inputs (r : ℝ → Input ℂ) : Prop where
  n : Regular fun t => (r t).n
  H : Regular fun t => (r t).H
  D : Regular fun t => (r t).D
  P : Regular fun t => (r t).P
  J : Regular fun t => (r t).J
  C : Regular fun t => (r t).C
  phase : Regular fun t => (r t).t

theorem cast {f : ℝ → ℝ} (h : Regular f) : Regular fun t => (f t : ℂ) :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn h

theorem fields (h : o.a = 0) (ha : Regular γ) :
    Inputs (fun t => data (pose o t (γ t))) := by
  have hx : Regular (chart o) :=
    autonomous (f := State.field) (fun _ ht => chart_deriv o (h.le.trans ht))
      (fun _ => State.smooth.contDiffAt)
  have hs : Regular o.s := (contDiff_apply ℝ ℝ 1).comp_contDiffOn hx
  have hR : Regular o.R := (((contDiff_apply ℝ ℝ 0).comp_contDiffOn hx).neg.exp).congr
    (fun _ ht => (o.area_eq (h.le.trans ht)).symm)
  have hc : Regular (fun t => cone (o.s t) (γ t)) :=
    hs.cosh.sub (ha.cos.mul hs.sinh)
  have hp (t : ℝ) (_ : t ∈ Ici (0:ℝ)) := (cone_pos (o.s t) (γ t)).ne'
  have hg : Regular o.φ := ((contDiff_apply ℝ ℝ 4).comp_contDiffOn hx).exp.congr
    (fun _ ht => (exp_log (o.φpos (h.le.trans ht))).symm)
  refine ⟨cast (((contDiff_apply ℝ ℝ 3).comp_contDiffOn hx).exp.congr
    (fun _ ht => (Flux.chart_n (h.le.trans ht)).symm)),
    cast ((regular_h.comp_contDiffOn hx).congr (fun _ ht => (Flux.chart_h (h.le.trans ht)).symm)),
    cast (hg.sqrt (fun _ ht => (o.φpos (h.le.trans ht)).ne')),
    cast ((contDiff_apply ℝ ℝ 2).comp_contDiffOn hx),
    cast (hR.mul hs.sinh),cast (hR.mul hs.cosh),?_⟩
  have hu := (cast ((hs.sinh.sub (ha.cos.mul hs.cosh)).div hc hp)).add
    ((cast (ha.sin.div hc hp)).mul (contDiffOn_const (c := Complex.I)))
  exact hu.congr fun t _ => Complex.mk_eq_add_mul_I _ _

theorem evaluate {r : ℝ → Input ℂ} (h : Inputs r)
    (hn : ∀ t ≥ 0, quad (r t) ≠ 0) :
    Regular (fun t => Pencil.index (quad (r t)) (cubic (r t))) := by
  let m := fun t => pencil (r t)
  have e := (h.J.pow 2).add (h.P.pow 2)
  have p (z : ℂ) : Regular fun _ => z := contDiffOn_const
  have x : Regular (fun t => (m t).xx) :=
    ((((p 2).mul h.H).mul h.P).sub (((p 2).mul h.C).mul h.J)).add
      ((e.sub ((p 3).mul (h.P.pow 2))).mul h.phase)
  have y : Regular (fun t => (m t).yy) :=
    ((((p 2).mul h.C).mul h.J).sub (((p 2).mul (h.H.sub h.n)).mul h.P)).add
      ((e.sub ((p 3).mul (h.J.pow 2))).mul h.phase)
  have b : Regular (fun t => (m t).bb) :=
    (e.mul h.phase).sub (((p 2).mul h.P).mul h.n)
  have u : Regular (fun t => (m t).xy) :=
    ((((p 2).mul h.C).mul h.P).add (((p 2).mul (h.H.sub h.n)).mul h.J)).sub
      ((((p 3).mul h.J).mul h.P).mul h.phase)
  have v : Regular (fun t => (m t).xb) := h.D.mul h.J
  have w : Regular (fun t => (m t).yb) := h.D.neg.mul h.P
  have d := (y.mul b).sub (w.pow 2)
  have i : Regular (fun t => quad (r t)) :=
    (((x.pow 2).sub d).add (u.pow 2)).add (v.pow 2)
  have j : Regular (fun t => cubic (r t)) :=
    (((x.mul d).add ((((p 2).mul u).mul v).mul w)).sub ((u.pow 2).mul b)).sub
      ((v.pow 2).mul y)
  have hz : ∀ t ∈ Ici (0:ℝ), (4:ℂ)*quad (r t)^3 ≠ 0 :=
    fun t ht => mul_ne_zero (by norm_num) (pow_ne_zero 3 (hn t ht))
  exact (((p 27).mul (j.pow 2)).mul (((p 4).mul (i.pow 3)).inv hz)).congr
    fun _ _ => div_eq_mul_inv ..

theorem signal (h : o.a = 0) (ha : Regular γ) :
    Regular (fun t => S (pose o t (γ t))) :=
  evaluate (fields h ha) (fun _ ht => Circuit.nonzero (h.le.trans ht) _)

end
end Tidal.Isolation
