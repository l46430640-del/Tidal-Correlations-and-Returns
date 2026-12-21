import Tidal.Realize.Correction
import Tidal.LocalWave.Travel

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Realize
noncomputable section
open scoped NNReal

open Bounds Strip Jets Singular
variable {α : Type*} {s : Scale α} {A : α → ℝ} {m k : ℕ} {δ G : ℝ}
variable {d : α → Vector m}
variable {u : α × ℝ → Domain m → State} {Q : α × ℝ → Domain m → ℂ} {π : α → Params m}
variable {h : Input s A d δ G}
open LocalWave (Wave onRay)

def measured (w : Wave) (a : ℝ) (j : Option Field) (x : ℝ) :=
  match j with
  | none => w.y a x .d
  | some .w => w.y a x .w
  | some .f => w.y a x .f
  | some .n => LocalWave.density (w.y a x)
  | some .M => w.y a x .m
  | some .F => w.y a x .p

theorem jet_congr {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) (n : ℕ) :
    iteratedDeriv n f x = iteratedDeriv n g x := by
  suffices iteratedDeriv n f =ᶠ[𝓝 x] iteratedDeriv n g from this.self_of_nhds
  induction n with
  | zero => simpa only [iteratedDeriv_zero]
  | succ n ih => rw [iteratedDeriv_succ,iteratedDeriv_succ]; exact ih.deriv

def InitialBound (w : Wave) (a C : ℝ) (k : ℕ) (x : ℝ) :=
  ∀ j : Option Field, ∀ n ≤ k, |iteratedDeriv n (measured w a j) x| ≤ C

namespace Solved
variable (q : Solved h u Q π)
include q

theorem physical (c : α → ℝ) : ∀ᶠ z in (s.space ℝ).l, ∀ t ≥ A z.1,
    (onRay u Q π c z.1).At (A z.1) t z.2 :=
  q.solution.model.real_solution q.small q.real c

theorem measurements (c : α → ℝ) : ∀ᶠ z in (s.space ℝ).l, ∀ j,
    measured (onRay u Q π c z.1) (A z.1) j =ᶠ[𝓝 z.2] outputs A u π z.1 j := by
  have hl := (q.solution.model.exact.1.reg .l).real
  have he : ∀ᶠ z in (s.space ℝ).l, (u (z.1,A z.1) (z.2,π z.1) .l).im = 0 := by
    filter_upwards [LocalWave.ray_slice q.small hl,Scale.lift ℝ q.real] with z hz hr
    exact hz _ le_rfl ⟨rfl,hr⟩
  filter_upwards [Scale.uniform_near he] with z hz j
  filter_upwards [hz] with x hx
  rcases j with _ | j
  · rfl
  cases j with
  | n =>
    change Real.exp (u (z.1,A z.1) (x,π z.1) .l).re =
      (Complex.exp (u (z.1,A z.1) (x,π z.1) .l)).re
    rw [Complex.exp_re,hx,Real.cos_zero,mul_one]
  | _ => rfl

theorem prescribed (c : α → ℝ) :
    ∀ᶠ i in s.l, Realized (d i) (measured (onRay u Q π c i) (A i)) := by
  filter_upwards [Scale.zero_mem (q.measurements c),q.realized] with i hi hv j
  exact (jet_congr (hi _) _).trans (hv j)

theorem bounded (c : α → ℝ) (k : ℕ) :
    ∃ b, ∀ᶠ z in (s.space ℝ).l, InitialBound (onRay u Q π c z.1) (A z.1) (s.size b z.1) k z.2 := by
  let f (j : Option Field × Fin (k+1)) (i : α) := iteratedDeriv j.2.val (outputs A u π i j.1)
  obtain ⟨b,hb⟩ := real_bound (s := s) (g := f)
    (fun j => (q.datum j.1).tame.real_order q.small h.late j.2)
  refine ⟨b,?_⟩
  filter_upwards [hb,q.measurements c] with z hz he j n hn
  rw [jet_congr (he j) n]
  exact hz (j,⟨n,Nat.lt_succ_of_le hn⟩)

end Solved

end
end Tidal.Realize
