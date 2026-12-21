import Tidal.Pilot.Hamilton

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Pilot
noncomputable section
open scoped NNReal

open Real Weaver Quadrature
open scoped ContDiff ENat
variable {A B P t s x ρ r C κ c θ : ℝ} {p : Point} {g : World} {F G : Scalar}

structure Charge where
  twist : ℝ
  first : ℝ
  second : ℝ

variable {m : Charge}

def rad (p : Point) := exp (-p.1)
def root (g : World) (p : Point) := exp (-p.1-g.f p/2)
def weight (g : World) (m : Charge) (p : Point) := rad p*exp (g.twist p)/m.twist
def shifted (g : World) (m : Charge) (p : Point) := m.second-m.first*g.q p

def metric (g : World) (m : Charge) : Form where
  l := fun p => weight g m p*root g p
  m := fun p => weight g m p*(m.first*factor g.f p)
  k := fun p => weight g m p*shifted g m p
  speed := AreaWave.a g.v
  push := fun p => g.density p*exp (2*g.twist p)/m.twist*shifted g m p

theorem rad_smooth (P : ℝ) : Smooth P rad := ⟨contDiff_fst.neg.exp,fun _ _ => rfl⟩

theorem smooth_shift (h : Solution P g) (m : Charge) : Smooth P (shifted g m) :=
  ⟨contDiff_const.sub (contDiff_const.mul h.second.smooth),
    fun t x => congrArg (fun z => m.second-m.first*z) (h.second.loop t x)⟩

theorem smooth_weight (h : Solution P g) (m : Charge) : Smooth P (weight g m) := by
  refine ⟨(((rad_smooth P).smooth.mul h.sm_d.exp).div_const m.twist),fun t x => ?_⟩
  have hv : g.v (t,x+P) = g.v (t,x) := h.driven.period _ _
  simp only [Evolve.cut,weight,rad,World.twist,AreaWave.b,hv]

theorem smooth_root (h : Solution P g) : Smooth P (root g) := by
  refine ⟨(contDiff_fst.neg.sub (h.first.smooth.div_const 2)).exp,fun t x => ?_⟩
  have hf : g.f (t,x+P) = g.f (t,x) := h.first.loop _ _
  simp only [Evolve.cut,root,hf]

theorem smooth_factor (h : Solution P g) : Smooth P (factor g.f) := by
  refine ⟨(contDiff_fst.add h.first.smooth).neg.exp,fun t x => ?_⟩
  have hf : g.f (t,x+P) = g.f (t,x) := h.first.loop _ _
  simp only [Evolve.cut,factor,hf]

theorem valid (h : Solution P g) (hm : 0 < m.twist) : Form.Valid P (metric g m) := by
  have hw := smooth_weight h m
  have hr := smooth_root h
  have hf := smooth_factor h
  have hs := smooth_shift h m
  refine ⟨⟨hw.smooth.mul hr.smooth,fun t x => congrArg₂ (·*·) (hw.loop t x) (hr.loop t x)⟩,
    ⟨hw.smooth.mul (contDiff_const.mul hf.smooth),fun t x =>
      congrArg₂ (fun a b => a*(m.first*b)) (hw.loop t x) (hf.loop t x)⟩,
    ⟨hw.smooth.mul hs.smooth,fun t x => congrArg₂ (·*·) (hw.loop t x) (hs.loop t x)⟩,
    ⟨sm_a h.driven,fun t x => congrArg exp ((field h.driven 0).loop t x)⟩,
    ⟨((h.sm_n.mul (contDiff_const.mul h.sm_d).exp).div_const _).mul hs.smooth,?_⟩,
    fun p => mul_pos (div_pos (mul_pos (exp_pos _) (exp_pos _)) hm) (exp_pos _),
    fun p => AreaWave.a_pos _ _⟩
  intro t x
  have hv : g.v (t,x+P) = g.v (t,x) := h.driven.period _ _
  have he : shifted g m (t,x+P) = shifted g m (t,x) := hs.loop _ _
  simp only [Evolve.cut,metric,World.density,World.ell,World.twist,AreaWave.l,AreaWave.b,hv,he]

end
end Tidal.Pilot
