import Tidal.AreaWave.Existence
import Tidal.Weaver.Diagonal
import Tidal.Weaver.Orientation

open Set Filter Topology Real
namespace Tidal.Weaver
noncomputable section
open Tidal.Domain
open scoped ContDiff Classical

/-! From the published Cauchy problem to the diagonal system. -/

def intake (r φ : ℝ) (n Q P V : ℝ → ℝ) : Data where
  U _ := 0
  A := Q
  α x := (1/n x)^2
  β x := log (r*√φ/n x)
  G _ := 0
  H _ := 0
  Ur x := -P x/(2*r*n x)
  Ar x := -V x/n x

def Data.turn (d : Data) : Data :=
  ⟨fun x => d.U (-x/L),fun x => d.A (-x/L),fun x => L^2*d.α (-x/L),
   fun x => d.β (-x/L),fun x => (-1/L)*d.G (-x/L),fun x => (-1/L)*d.H (-x/L),
   fun x => d.Ur (-x/L),fun x => d.Ar (-x/L)⟩

variable {A φ : ℝ} {n Q P V : ℝ → ℝ} {g : Metric}

theorem turn_slice {r : ℝ} (s : Development 1 1 g) (hr : 0 < r) :
    (g.turn L).slice r = (g.slice r).turn := by
  simp only [Metric.slice,Metric.turn,Data.turn,
    rad_turn s.U pos (p := (r,_)) hr,rad_turn s.A pos (p := (r,_)) hr,orient,point,one_mul]

theorem turn_prepare (r φ : ℝ) (n Q P V : ℝ → ℝ) :
    (prepare r φ n Q P V).turn = intake r φ n Q P V := by
  have hL := pos
  have he (x) : chart (-x/L) = x := by unfold chart; field_simp
  simp only [prepare,Data.turn,he,mul_zero,intake,Data.mk.injEq]
  simp only [true_and,and_true]
  funext x
  ring_nf
  field_simp

theorem develop (hc : Compatible A φ n Q P V) :
    ∃ g, Cylinder g ∧ g.slice (exp (-A)) = intake (exp (-A)) φ n Q P V := by
  obtain ⟨g,s,hg⟩ := AreaWave.existence _ _ (admissible hc)
  exact ⟨g.turn L,turn_development s pos,by rw [turn_slice s (exp_pos _),hg,turn_prepare]⟩

theorem state_initial (s : Cylinder g) (hc : Compatible A φ n Q P V)
    (hi : g.slice (exp (-A)) = intake (exp (-A)) φ n Q P V) (x : ℝ) :
    g.state (exp (-A),x) = source φ n Q P V x := by
  let r := exp (-A)
  have hr : 0 < r := exp_pos _
  have hp : 0 < (r,x).1 := hr
  have hn := hc.positive x
  have hφ := sqrt_pos.mpr hc.twist
  have hu : (fun y => g.U (r,y)) = fun _ => 0 := congrArg Data.U hi
  have ha : (fun y => g.A (r,y)) = Q := congrArg Data.A hi
  have hm : g.m (r,x) = 1/n x := by
    have hα : g.α (r,x) = (1/n x)^2 := congrFun (congrArg Data.α hi) x
    rw [Metric.m,hα,sqrt_sq (by positivity)]
  have hd : g.φ (r,x) = φ := by
    have hb : g.β (r,x) = log (r*√φ/n x) := congrFun (congrArg Data.β hi) x
    rw [Metric.φ,Metric.D,hm,hb,exp_log (by positivity)]
    change (r*√φ/n x/r/(1/n x))^2=φ
    field_simp
    exact sq_sqrt hc.twist.le
  have hY : g.Y (r,x) = 1 := by simp [Metric.Y,congrFun hu x]
  have hu' : rad g.U (r,x) = -P x/(2*r*n x) := congrFun (congrArg Data.Ur hi) x
  have ha' : rad g.A (r,x) = -V x/n x := congrFun (congrArg Data.Ar hi) x
  have hu₀ : ang g.U (r,x) = 0 := by rw [← (angular (s.U.d hp)).deriv,hu,deriv_const]
  have ha₀ : ang g.A (r,x) = deriv Q x := by rw [← (angular (s.A.d hp)).deriv,ha]
  have hg : g.G (r,x) = 0 := congrFun (congrArg Data.G hi) x
  have hh : g.H (r,x) = 0 := congrFun (congrArg Data.H hi) x
  change g.state (r,x) = _
  simp only [Metric.state,Metric.F,Metric.w,Metric.u,Metric.y,Metric.z,source,
    hd,hm,hY,hu',ha',hu₀,ha₀,hg,hh,congrFun ha x]
  congr 1 <;> field_simp
  ring

theorem areal : ArealExistence := by
  intro A φ n Q P V hc
  obtain ⟨g,s,hi⟩ := develop hc
  exact ⟨s.solution A,s.global (state_initial s hc hi)⟩

end
end Tidal.Weaver
