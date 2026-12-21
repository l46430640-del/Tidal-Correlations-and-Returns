import Tidal.Belt.Read
import Tidal.Belt.Width
import Tidal.Sharp.Fast

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Belt
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Flux Residue Optics
open scoped Classical Filter
variable {a : Train} {γ : ℝ → ℝ} {v : ℝ → Velocity} {t u C κ c : ℝ} {i : ℕ}

variable {ι : Type} {j : ι → ℕ} {τ : ι → ℝ} {l : Filter ι} {w : Ultrafilter ι}

def error (T : ℝ) := exp (-(4*T+Xi T/8))

theorem accurate (ht : Tendsto (current (fun _ => a) j) l atTop)
    (hw : ∀ᶠ i in l, Central a (j i) (τ i) C)
    (hv : Geodesic a.o γ v) (hm : moving a.o c (γ 0) (v 0)) (κ : ℝ) :
    ∀ᶠ i in l, |balance (matrix a.o γ v (τ i))-1| ≤ error (a.o.T (τ i)+κ) := by
  apply ultra
  intro w hw'
  have h := ht.mono_left hw'
  have hh : Sharp.Fast (fine h) (fun i => 4*(a.o.T (τ i)+κ)+Xi (a.T (j i)))
      (fun i => balance (matrix a.o γ v (τ i))-1) :=
    equality h (hw.filter_mono hw') hv hm κ
  filter_upwards [hh.estimate,hw.filter_mono hw',h.eventually (eventually_gt_atTop 4),
    h.eventually (eventually_ge_atTop (4*|κ|))] with i hi hc h₁ h₂
  exact hi.trans (exp_le_exp.mpr (by linarith only [hc.physical h₂ h₁]))

theorem all_points {P Q : ℕ → ℝ → Prop}
    (h : ∀ (l : Filter (ℕ × ℝ)), Tendsto Prod.fst l atTop →
      (∀ᶠ p in l, P p.1 p.2) → ∀ᶠ p in l, Q p.1 p.2) :
    ∀ᶠ i in atTop, ∀ t, P i t → Q i t := by
  let U := {p : ℕ × ℝ | P p.1 p.2}
  have he := h (comap Prod.fst atTop ⊓ 𝓟 U) (tendsto_comap.mono_left inf_le_left)
    (eventually_inf_principal.mpr (.of_forall fun _ h => h))
  rw [eventually_inf_principal,eventually_comap] at he
  exact he.mono fun i hi t ht => hi (i,t) rfl ht

theorem interval (hv : Geodesic a.o γ v) (hm : moving a.o c (γ 0) (v 0)) (κ C : ℝ) :
    ∀ᶠ i in atTop, ∀ t, Central a i t C →
      |balance (matrix a.o γ v t)-1| ≤ error (a.o.T t+κ) := by
  refine all_points (P := fun i t => Central a i t C)
    (Q := fun _ t => |balance (matrix a.o γ v t)-1| ≤ error (a.o.T t+κ)) ?_
  intro l ht hw
  exact accurate (a := a) (j := Prod.fst) (τ := Prod.snd) (a.diverges.comp ht) hw hv hm κ

/-- The normalized difference decays faster than the fourth power
of the area on a growing interval, including the two poles. -/
theorem power (ha : Controlled a C) (hv : Geodesic a.o γ v)
    (hm : moving a.o c (γ 0) (v 0)) (κ : ℝ) :
    ∀ᶠ i in atTop, ∀ t ∈ arc a i, |a.o.s t| ≤ radius a i κ →
      |balance (matrix a.o γ v t)-1| ≤ error (a.o.T t+κ) := by
  filter_upwards [interval hv hm κ C,interior ha κ] with i hi he t ht hs using hi t (he t ht hs)

end
end Tidal.Belt
