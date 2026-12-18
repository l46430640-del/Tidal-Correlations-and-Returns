import Tidal.Areal.Flux

open Set Filter Topology Real
namespace Tidal.Areal
noncomputable section
open Turn State Flux MeasureTheory
open scoped Classical

/-! Differentiating in T gives the four displayed radial equations.
The third variable here is n itself, not its logarithm. -/

open Tidal.Generic
variable {A B : ℝ} {u : Screen} {x : State} {t : ℝ}

def rate (T : ℝ) (v : Screen) : Screen :=
  ![v 1/v 2, -exp (-T)^2*sinh (v 0)*cosh (v 0)/v 2,
    -exp (v 3)/(2*v 2),4-2*State.h (initial T v)/v 2]

theorem area_strict (x : State) (ht : 0 < t) :
    HasStrictDerivAt (fun s => flow s x 0) (n (flow t x)) t := by
  have hc : ContinuousAt (fun s => n (flow s x)) t :=
    Selection.cont_n.continuousAt.comp (dflow x ht.le).continuousAt
  exact hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    ((lt_mem_nhds ht).mono fun s hs => hasDerivAt_pi.mp (dflow x hs.le) 0) hc

theorem initial_at (x : State) : initial (x 0) (atTime x) = x := by
  ext i
  fin_cases i <;> simp [initial,atTime]

theorem in_time (x : State) (ht : 0 < t) :
    HasDerivAt (fun s => atTime (flow s x))
      (n (flow t x) • rate (flow t x 0) (atTime (flow t x))) t := by
  have hz (i) := hasDerivAt_pi.mp (dflow x ht.le) i
  have hp : 0 < n (flow t x) := exp_pos _
  rw [rate,initial_at]
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert! hz 1 using 1
    change n (flow t x)*(flow t x 2/n (flow t x)) = flow t x 2
    field_simp
  · convert! hz 2 using 1
    change n (flow t x)*(_/n (flow t x)) = _
    rw [mul_div_cancel₀ _ hp.ne']; rfl
  · convert! (hz 3).exp using 1
  convert! hz 4 using 1
  change n (flow t x)*(4-2*State.h (flow t x)/n (flow t x)) =
    4*n (flow t x)-2*State.h (flow t x)
  field_simp

theorem equations (hu : 0 < u 2) (ht : 0 < t) (he : flow t (initial A u) 0 = B) :
    HasDerivAt (fun T => advance A T u) (rate B (advance A B u)) B := by
  subst B
  let x := initial A u
  let T := fun s => flow s x 0
  have hd := area_strict x ht
  have hp : n (flow t x) ≠ 0 := (exp_pos _).ne'
  let g := hd.localInverse T _ t hp
  have hi : g (T t) = t := (hd.eventually_left_inverse hp).self_of_nhds
  have hg : HasDerivAt g (n (flow t x))⁻¹ (T t) := (hd.to_localInverse hp).hasDerivAt
  have hf := in_time x ht
  have hv := HasDerivAt.scomp (T t) (h := g)
    (show HasDerivAt (fun s => atTime (flow s x))
      (n (flow t x) • rate (T t) (atTime (flow t x))) (g (T t)) from hi.symm ▸ hf) hg
  rw [inv_smul_smul₀ hp] at hv
  rw [connection (landing (A := A) ht hu rfl)]
  refine hv.congr_of_eventuallyEq ?_
  have hs : ∀ᶠ y in 𝓝 (T t), 0 < g y := hg.continuousAt (lt_mem_nhds (hi.symm ▸ ht))
  filter_upwards [hs,hd.eventually_right_inverse hp] with y hy h
  exact connection (landing hy hu h)

end
end Tidal.Areal
