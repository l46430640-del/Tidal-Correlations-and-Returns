import Tidal.Sundial.Residual

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Sundial
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Flux
open scoped Classical Filter
variable {o : Orbit} {a : Train} {γ ψ : ℝ → ℝ} {v : ℝ → Velocity}
  {x C L B K δ t u c : ℝ} {i k : ℕ} {J : ℕ → ℕ}

def Result (o : Orbit) (γ : ℝ → ℝ) (v : ℝ → Velocity) (fast : Prop)
    (L c t u : ℝ) :=
  let W := matrix o γ v t
  let a := Duration.left o γ v t
  let ε := exp (-(c*Xi (o.T t)))
  Rest.usable W ∧ (fast ↔ L ≤ Rest.gain W) ∧
  |1/Rest.gain W-(if fast then 0 else 1)| ≤ ε ∧
  |Rest.time W/a-1| ≤ ε ∧
  |Rest.time W/(proper o γ v u-proper o γ v t)-1| ≤ ε ∧
  0 < Duration.left o γ v u ∧ Duration.left o γ v u ≤ 2*ε*a

def Holds (a : Train) (γ : ℝ → ℝ) (v : ℝ → Velocity) (δ : ℝ) (fast : Prop) :=
  ∃ c > 0, ∀ L > 1, ∀ᶠ i in atTop, ∀ t, Measured a γ δ i t →
    ∀ u ≥ crest a i, Result a.o γ v fast L c t u

variable {fast : Prop}

theorem both (h : Rest.Clock a.o γ v)
    (ht : Tendsto (fun p => a.o.T (start p)) (past a γ δ) atTop)
    (hp : Rest.Prediction (past a γ δ) a.o γ v start stop fast) : Holds a γ v δ fast := by
  unfold Rest.Prediction at hp
  obtain ⟨c₁,h₁,H₁⟩ := hp.inverse
  obtain ⟨c₂,h₂,H₂⟩ := hp.future
  obtain ⟨c₃,h₃,H₃⟩ := hp.next
  let c := min c₁ (min c₂ c₃)
  have hc : 0 < c := lt_min h₁ (lt_min h₂ h₃)
  refine ⟨c,hc,fun L hL => ?_⟩
  apply all (P := fun p => Result a.o γ v fast L c (start p) (stop p))
  filter_upwards [observation,hp.regular,hp.threshold ht hL,H₁,H₂,H₃,
    (xi_top.comp ht).eventually (eventually_gt_atTop 0)] with p hr hh hL' hb hf hn hx
  simp only [Function.comp_apply] at hx
  have he {d : ℝ} (hd : c ≤ d) : exp (-(d*Xi (a.o.T (start p)))) ≤
      exp (-(c*Xi (a.o.T (start p)))) :=
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hd hx.le))
  simp only [add_sub_cancel_right] at hb
  have hf' := hf.trans (he ((min_le_right ..).trans (min_le_left ..)))
  have hn' := hn.trans (he ((min_le_right ..).trans (min_le_right ..)))
  refine ⟨hh.1,hL',hb.trans (he (min_le_left ..)),hf',hn',?_⟩
  exact residual h (h.zero.ge.trans (active hr.1.1)) (hr.1.1.2.trans hr.2)
    (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hc hx))) hf' hn'

theorem geodesic (ha : Controlled a C) (hd : 0 < δ)
    (hv : Geodesic a.o γ v) (c : ℝ) : Holds a γ v δ (moving a.o c (γ 0) (v 0)) :=
  both (Rest.falling hv) (series ha hd (Particle.reduce a.o γ v)).late_time (falling ha hd hv c)

theorem normal (ha : Controlled a C) (hd : 0 < δ) (hz : a.o.a = 0) (x : ℝ) :
    Holds a (fun _ => x) (fun _ => Rest.still) δ False :=
  both (Rest.normal_clock hz x) (series ha hd (fun _ => ![x,0])).late_time
    (static_clock ha hd hz x)

end
end Tidal.Sundial
