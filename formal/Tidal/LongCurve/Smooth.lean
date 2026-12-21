import Tidal.LongCurve.Window

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LongCurve
noncomputable section
open scoped NNReal

open Real Turn Flux LongWave Ribbon
open scoped ENNReal
variable {C M B L δ η T t s u R a b ε r : ℝ} {x : State} {v z U D : Datum} {K : Set Datum}
  {k m : ℕ} {o : Orbit}
open Homogeneous Quadrature Insertion Reduced Landing
open scoped ContDiff ENat
variable {P A E F d θ κ ν x₀ α β : ℝ} {g G W : World} {Y : ℝ → World}

def frequency (m : ℕ) (E ε : ℝ) := exp E*ε^m
def input (m : ℕ) (g : World) (E : ℝ) (v : Datum) (ε : ℝ) : State :=
  let z := param (base g E) v ε
  ![frequency m E ε,ε,z 0,log (z 1),z 2]

theorem at_zero (hm : 2 ≤ m) (g : World) (E : ℝ) (v : Datum) :
    input m g E v 0 = origin g E := by
  simp [input,frequency,param,zero_pow (by omega : m ≠ 0),base,origin]

theorem smooth (m : ℕ) (g : World) (E : ℝ) (v : Datum) :
    ContDiffAt ℝ ∞ (input m g E v) 0 := by
  have hn : ContDiffAt ℝ ∞ (fun ε : ℝ => log (Homogeneous.density g E+ε*v 1)) 0 :=
    ContDiffAt.log (by fun_prop) (by simpa using (Homogeneous.positive g E).ne')
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [input,frequency,param,base] <;> fun_prop

theorem together {f : ℝ → State} {H : Insertion.Param → Reduced.Vector}
    (hf : ContDiffAt ℝ ∞ f 0) (hH : ContDiff ℝ ∞ H) (x : ℝ) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => H (f z.1,z.2)) (0,x) := by
  have hd : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => f z.1) (0,x) :=
    hf.comp (f := Prod.fst) (0,x) contDiffAt_fst
  exact hH.contDiffAt.comp (0,x) (hd.prodMk contDiffAt_snd)

theorem at_slice (m : ℕ) (g : World) (E P d : ℝ) (v : Datum) (x : ℝ) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ =>
      Reduced.slice E (patch g E P d (input m g E v z.1)) z.2) (0,x) :=
  together (smooth m g E v) ((vary g E P d).slice E) x

theorem scale_eq (h₀ : o.a = 0)
    (h : State.chart o 0 = Ribbon.launch (time m ε) D) (he : 0 < ε) (E : ℝ) :
    exp (offset o E) = frequency m E ε ∧ clock o (offset o E) o.a = E := by
  have hu : o.T 0 = time m ε := congrFun h 0
  exact ⟨by rw [offset,hu,time,neg_mul,sub_neg_eq_add,exp_add,exp_nat_mul,exp_log he]; rfl,placed h₀ E⟩

theorem coat (he : 0 < ε)
    (h : State.chart o 0 = Ribbon.launch (time m ε) (param (base g E) v ε))
    (h₀ : o.a = 0) :
    input m g E v ε = data o (exp (offset o E)) ε := by
  ext i
  fin_cases i
  · exact (scale_eq h₀ h he E).1.symm
  · rfl
  · exact (congrFun h 2).symm
  · exact (congrFun h 3).symm
  exact (congrFun h 4).symm

end
end Tidal.LongCurve
