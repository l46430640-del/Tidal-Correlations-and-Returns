import Tidal.Snapshot.Rigidity
import Tidal.Circuit.Lift
import Tidal.Returns.Measured

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Snapshot
noncomputable section
open scoped NNReal

open Real Tidal.Frame Tides
open scoped ComplexConjugate Classical
variable {k t u v w x y d θ σ ρ : ℝ} {z : ℂ} {M : Mat}

open Turn
variable {o : Orbit}

variable {K κ c α : ℝ}

open Geometry Quadrature Replica
variable {g f : Model} {q : Orbit} {T U : ℝ}

namespace Data
variable (a : Data)

def clock := 4*a.ν*a.d^2/a.height
def bearing := (⟨a.u,a.j⟩:ℂ)*(⟨a.cosine,a.sine⟩:ℂ)

end Data

def radialPhase (o : Orbit) (t : ℝ) : ℂ :=
  (⟨o.p t/√(o.e t),o.j t/√(o.e t)⟩:ℂ)

theorem unit (ht : o.a ≤ t) : ‖radialPhase o t‖ = 1 := by
  have he := Surge.positive ht
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  dsimp only [radialPhase]
  rw [← sq,← sq,div_pow,div_pow,← add_div,sq_sqrt he.le]
  exact div_self he.ne'

theorem bearing (ht : o.a ≤ t) (hs : σ^2 = 1) (θ K κ : ℝ) :
    (readAt o t θ K κ σ).bearing = radialPhase o t*Circuit.turn θ := by
  rw [Data.bearing,readAt,(angles ht hs ..).1,(angles ht hs ..).2,Circuit.parts]
  rcases sq_eq_one_iff.mp hs with rfl|rfl <;>
    apply Complex.ext <;> simp [radialPhase,polar,input,pose] <;> ring

theorem clock (ht : o.a ≤ t) (hs : σ^2 = 1) (K κ θ : ℝ) :
    (readAt o t θ K κ σ).clock = K^2*exp (4*Landing.clock o κ t) := by
  have hr := o.rpos ht
  have he := Surge.positive ht
  have hd := sqrt_pos.mpr (o.φpos ht)
  have hu := cone_pos (o.s t) θ
  have hf : exp (-Landing.clock o κ t) = o.R t/exp κ := by
    rw [Landing.clock,neg_add,exp_add,o.area_eq ht,exp_neg,div_eq_mul_inv]
  rw [show exp (4*Landing.clock o κ t) = (exp (-Landing.clock o κ t)^4)⁻¹ by
    rw [← exp_nat_mul,← exp_neg]; push_cast; ring_nf,hf,Data.clock,readAt,height ht hs]
  simp only [polar,input,pose,gain,lapse,mul_pow,root_sq]
  field_simp

def spin (y : State) : ℂ :=
  ⟨y 2/√(Returns.energy y),State.j y/√(Returns.energy y)⟩

def rotation (g : Model) (κ θ T : ℝ) : ℂ :=
  spin (Returns.state g κ θ T)*Circuit.turn θ

theorem factor (h : Returns.Initial g o κ c θ) (T : ℝ) :
    0 < Returns.energy (Returns.state g κ θ T) ∧ ‖rotation g κ θ T‖ = 1 ∧
    ∀ x, let a := decode (g.physical (T,x))
         a.clock = g.K^2*exp (4*T) ∧ a.bearing = rotation g κ θ T*Circuit.turn (exp κ*x) := by
  obtain ⟨w,_,hT,hg⟩ := h.entire T
  let e := Returns.base w κ c θ
  let t := e.time T
  have ht : w.a ≤ t := e.time_mem T
  have he : Landing.clock w κ t = T := Reference.right (r := e) hT
  have hs : Returns.state g κ θ T = State.chart w t := (Returns.through_time hg hT).1
  have hr : rotation g κ θ T = radialPhase w t*Circuit.turn θ := by
    rw [rotation,hs,spin,Returns.chart_energy ht,State.j,show State.R (State.chart w t) = w.R t
      from w.area_eq ht]
    rfl
  rw [hr,hs,Returns.chart_energy ht]
  refine ⟨Surge.positive ht,?_,?_⟩
  · simp [unit ht,Circuit.turn,Complex.norm_exp]
  intro x a
  obtain ⟨_,σ,hσ,hd⟩ := polar_data (Returns.copy (Returns.represents hg) ht x)
  rw [he] at hd
  unfold a
  rw [hd,clock ht hσ,he,bearing ht hσ,Circuit.multiply,mul_assoc]
  exact ⟨rfl,rfl⟩

theorem slice (h : Returns.Initial g o κ c θ) (T : ℝ) :
    ∃ q : ℂ, ‖q‖ = 1 ∧ ∀ x,
      let a := decode (g.physical (T,x))
      a.clock = g.K^2*exp (4*T) ∧ a.bearing = q*Circuit.turn (exp κ*x) :=
  ⟨_,(factor h T).2⟩

end
end Tidal.Snapshot
