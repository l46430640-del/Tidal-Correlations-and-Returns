import Tidal.Singular.Recover
import Tidal.LocalWave.Constraint

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Singular
noncomputable section
open scoped NNReal

open Bounds Strip
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {b : α × ℝ → X → Free} {u v : α × ℝ → X → State}
variable {s : Scale α} {γ : ℝ} {p : EndData α X}

/-- The single terminal condition on the extension of the twist. -/
def Balanced (s : Scale α) (e : X) (p : EndData α X) :=
  ∀ᶠ z in (s.space X).l,
    2 * Jets.D e (p.d z.1) z.2 + p.g z.1 z.2 * Jets.D e (p.f z.1) z.2 = 0

theorem Margins.balance (h : Margins s R p γ) (he : Balanced s e p) :
    ∀ᶠ z in (h.band.space X).l, 2 * Jets.D e (p.dLine z.1) z.2 +
      p.g z.1.1 z.2 * p.sLine e z.1 z.2 = 0 := by
  have hg := datum_space (B := h.band) h.g e
  have hv := (Rate.const 1).sub ((hg.pow 2).div 4)
  have hd := (datum_space (B := h.band) h.d e).add (hv.mul (Space.constant p.elapsed))
  filter_upwards [(h.band.fst.space X).tends.eventually he,Space.value hd h.dLine.1] with z hz he'
  change 2 * Jets.D e (p.d z.1.1) z.2 +
    p.g z.1.1 z.2 * Jets.D e (p.f z.1.1) z.2 = 0 at hz
  refine Eq.trans ?_ hz
  unfold EndData.sLine
  have hm : Jets.D e (p.dLine z.1) z.2 = _ := he'
  rw [hm]
  ring

theorem normalized {β : Type*} {t : Scale β} {A : β → ℝ}
    {a b c d l : β → ℂ} (h : Late t A)
    (ha : Tiny t A a) (hb : Moderate t A (fun i => Complex.exp (b i)))
    (hc : Tiny t A c) (hd : Moderate t A d)
    (hl : Moderate t A (fun i => Complex.exp (-l i))) :
    Tiny t A (fun i => Complex.exp (-l i) *
      (Complex.exp (l i + b i) * a i + c i * d i)) := by
  have h₁ := hb.product ha (v := fun i => a i * Complex.exp (b i))
    (.of_forall fun _ => norm_mul_le _ _)
  have h₂ := (hd.mul hl).product hc (v := fun i => c i * (d i * Complex.exp (-l i)))
    (.of_forall fun _ => norm_mul_le _ _)
  apply (h₁.add h₂ h).congr
  exact .of_forall fun i => by
    dsimp only
    rw [mul_add,← mul_assoc (Complex.exp (-l i)) _ (a i),← Complex.exp_add,neg_add_cancel_left]
    ring

namespace Weighted
variable (q : Weighted s R p e γ u) [FiniteDimensional ℂ X]
include q

theorem fast_balance (hb : Balanced s e p) :
    Tiny (q.data.band.space X) (fun z => z.1.2)
      (fun z => 2 * jet e (recover p e γ u) z.1 z.2 .d +
        recover p e γ u z.1 z.2 .w * recover p e γ u z.1 z.2 .s) := by
  have h₂ : Mild q.data.band R (fun _ _ => 2) := .const (by simp)
  have hx := q.prepared.rho.mul ((q.solution.fast .d).spatial q.axis).mild
  have h₁ := ((h₂.mul_fast hx).add ((q.accurate .w).mul (q.mild .s))).add
    (q.prepared.g.mul_fast q.flux)
  apply h₁.2.congr
  filter_upwards [q.data.balance hb,q.derivatives] with z hz hj
  rw [hj]
  change 2 * ((p.free e γ z.1 z.2).ρ * jet e u z.1 z.2 .d) +
      ((p.free e γ z.1 z.2).speed (u z.1 z.2) - p.g z.1.1 z.2) *
        (p.free e γ z.1 z.2).slope (u z.1 z.2) +
      p.g z.1.1 z.2 * ((p.free e γ z.1 z.2).ρ * u z.1 z.2 .s) =
    2 * (Jets.D e (p.dLine z.1) z.2 + (p.free e γ z.1 z.2).ρ * jet e u z.1 z.2 .d) +
      (p.free e γ z.1 z.2).speed (u z.1 z.2) * (p.free e γ z.1 z.2).slope (u z.1 z.2)
  simp only [Free.slope,EndData.free]
  linear_combination -hz

theorem scaled_small (hb : Balanced s e p) :
    Tiny (q.data.band.space X) (fun z => z.1.2)
      (fun z => Complex.exp (-p.l z.1.1 z.2) *
        LocalWave.constraint e (recover p e γ u) z.1 z.2) := by
  have hr := (q.prepared.rho.mul (q.correction .l)).exp_mild
  have hp : Fast q.data.band R (fun z x => recover p e γ u z x .p) :=
    (q.prepared.rho.mul (q.prepared.pol_small q.correction).mild).mul (q.correction .p)
  have hl (z : α × ℝ) (x : X) : recover p e γ u z x .l =
      p.l z.1 x + (p.free e γ z x).ρ * u z x .l := rfl
  simp only [LocalWave.constraint,LocalWave.residual,hl]
  exact normalized (t := q.data.band.space X) (A := fun z => z.1.2)
    (a := fun z => 2 * jet e (recover p e γ u) z.1 z.2 .d +
      recover p e γ u z.1 z.2 .w * recover p e γ u z.1 z.2 .s)
    (b := fun z => (p.free e γ z.1 z.2).ρ * u z.1 z.2 .l)
    (c := fun z => recover p e γ u z.1 z.2 .p)
    (d := fun z => recover p e γ u z.1 z.2 .m)
    (l := fun z => p.l z.1.1 z.2)
    (q.data.band.late.space X) (q.fast_balance hb) hr.2 hp.2 (q.mild .m).2 (q.data.lift q.data.invn).2

theorem exact (hb : Balanced s e p) :
    LocalWave.Exact q.data.band R e (recover p e γ u) := by
  have h := (Time.static (fun i x => Complex.exp (-p.l i x))).mul (q.flow.momentum q.axis)
  have hz := h.point (dg := fun _ _ => 0) (fun _ _ => by ring)
  have he := Time.vanish hz (.of_forall fun _ => Ici_mem_atTop _) (q.scaled_small hb)
  exact ⟨q.flow,he.mono fun _ hi => (mul_eq_zero.mp hi).resolve_left (Complex.exp_ne_zero _)⟩

end Weighted

end
end Tidal.Singular
