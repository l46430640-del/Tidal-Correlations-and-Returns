import Tidal.Singular.Terminal
import Tidal.Strip.Across

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Singular
noncomputable section
open scoped NNReal

open Bounds Strip
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {b : α × ℝ → X → Free} {u v : α × ℝ → X → State}
variable {s : Scale α} {γ : ℝ} {p : EndData α X}
variable {h : Margins s R p γ} {Q : α × ℝ → X → ℂ}

def light (t : ℂ) (y : State) := Complex.exp (-t) * LocalWave.invn y

def component (t : ℂ) (y : State) : Fin 4 → ℂ
  | 0 => y .w
  | 1 => Complex.exp (-(t + y .f)) * LocalWave.invn y * y .m
  | 2 => light t y * y .s
  | 3 => Complex.exp (y .f) * y .p * LocalWave.invn y

def final (g : ℂ) (i : Fin 4) := if i = 0 then g else 0

theorem scaled_derivative [FiniteDimensional ℂ X]
    {f g : α × ℝ → X → ℂ} (hf : Fast B R f) (hg : Mild B R g) (he : e ∈ R) :
    Fast B R (fun z x => f z x * Jets.D e (g z) x) := by
  have h₁ := Space.value ((hf.1.space e).mul (hg.1.space e)) (hf.mul hg).1
  apply fast_of_congr (((hf.mul hg).spatial he).sub ((hf.spatial he).mul hg))
  filter_upwards [h₁] with z hz
  rw [hz,add_sub_cancel_left]

namespace Terminal
variable (q : Terminal h e u Q)
include q

theorem twist : Fast h.band R (fun z x => Complex.exp (u z x .d)) :=
  h.twist (q.error .d)

theorem inv_mild : Mild h.band R (fun z x => LocalWave.invn (u z x)) :=
  .of_bound (q.exact.1.reg .l).neg.exp q.inverse.size

theorem signal : Fast h.band R (fun z x => light z.2 (u z x)) := by
  refine (Fast.exp Regular.time.neg zero_lt_one ?_).mul q.inv_mild
  filter_upwards with z
  simp

theorem agreement [FiniteDimensional ℂ X] (he : e ∈ R) (i : Fin 4) :
    Fast h.band R (fun z x => component z.2 (u z x) i - final (p.g z.1 x) i) := by
  fin_cases i
  · exact q.error .w
  · have hm : Mild h.band R (fun z x => u z x .m) := by
      simpa only [reference,sub_add_cancel] using (q.error .m).mild.add (h.lift h.m)
    simp [final]
    exact ((h.red (f := fun z x => u z x .f) (q.error .f)).mul q.inv_mild).mul hm
  · have hs : Mild h.band R (fun z x => u z x .s) := by
      simpa only [reference,sub_add_cancel] using (q.error .s).mild.add (h.sLine he)
    simp [final,Fin.ext_iff]
    exact q.signal.mul hs
  · simp [final,Fin.ext_iff]
    exact q.blue.mul q.inv_mild

theorem profile [FiniteDimensional ℂ X] (he : e ∈ R) (i : Fin 4) :
    Mild h.band R (fun z x => component z.2 (u z x) i) := by
  have hm : Mild h.band R (fun z x => final (p.g z.1 x) i) := by
    by_cases hi : i = 0
    · subst i
      exact h.lift h.g
    · simp only [final,hi,ite_false]
      exact .const rfl
  simpa only [sub_add_cancel] using (q.agreement he i).mild.add hm

theorem gradients [FiniteDimensional ℂ X] (he : e ∈ R) (i : Fin 4) :
    Fast h.band R (fun z x => light z.2 (u z x) *
      Jets.D e (fun y => component z.2 (u z y) i) x) :=
  scaled_derivative q.signal (q.profile he i) he

end Terminal

end
end Tidal.Singular
