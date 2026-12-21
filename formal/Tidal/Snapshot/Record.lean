import Tidal.Snapshot.Circle
import Tidal.Collar.Base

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

namespace Data
variable (a : Data) (K κ x : ℝ)

def p := a.u*a.strength K κ
def density := a.N*a.strength K κ
def H := (a.b+a.N)*a.strength K κ
def twist := log (a.d*a.strength K κ)-log (a.density K κ)

def fields : Takeoff.Profile
  | .f => fun y => -log (a.inverse κ x y)
  | .w => fun y => -a.p K κ*a.tiltAt κ x y/a.density K κ
  | .n => fun _ => a.density K κ
  | .M => fun y => -exp κ*a.slope*a.tiltAt κ x y/a.inverse κ x y
  | .F => fun y => a.p K κ*a.si κ x y

/-- All Cauchy fields on the period, given one reading and the constants
that specify the marking. The angular origin is not an input. -/
def record (c : ℝ) : Collar.Piece :=
  ⟨a.fields K κ x,fun _ => a.twist K κ,
    fun y => c+(2*a.H K κ-a.p K κ*a.co κ x y)/exp κ⟩
end Data

theorem recovered (ht : o.a ≤ t) (hs : σ^2 = 1) (hk : 0 < K) (κ θ : ℝ) :
    let a := readAt o t θ K κ σ
    a.p K κ = σ*o.p t ∧ a.density K κ = o.n t ∧ a.H K κ = o.h t ∧
      a.twist K κ = Landing.twist o t := by
  have he := sqrt_pos.mpr (Surge.positive ht)
  dsimp only [Data.p,Data.density,Data.H,Data.twist]
  rw [strength ht hs hk]
  simp only [readAt,polar,input,pose,div_mul_cancel₀ _ he.ne',Landing.twist,
    log_sqrt (o.φpos ht).le]
  rw [← add_div,sub_add_cancel,div_mul_cancel₀ _ he.ne']
  simp

theorem fields (ht : o.a ≤ t) (hs : σ^2 = 1) (hk : 0 < K) (κ θ x : ℝ) :
    (readAt o t (θ+exp κ*x) K κ σ).fields K κ x = Landing.original o (exp κ) t θ := by
  funext i y
  obtain ⟨hp,hn,_⟩ := recovered ht hs hk κ (θ+exp κ*x)
  obtain ⟨hi,hh⟩ := circle ht hs θ K κ x y
  obtain ⟨_,hj⟩ := radial ht hs (θ+exp κ*x) K κ
  obtain ⟨_,hf⟩ := move ht hs θ K κ x y
  cases i <;> simp only [Data.fields,Landing.original,Takeoff.circle,hp,hn,hi,hh,hj,hf]
  all_goals rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring

theorem record (ht : o.a ≤ t) (hs : σ^2 = 1) (hk : 0 < K) (κ θ x c : ℝ) :
    (readAt o t (θ+exp κ*x) K κ σ).record K κ x c = Collar.base o (exp κ) c t θ := by
  obtain ⟨hp,_,hH,hd⟩ := recovered ht hs hk κ (θ+exp κ*x)
  rw [Data.record,fields ht hs hk,hd,hH,hp,Collar.base]
  congr 1
  funext y
  rw [(move ht hs θ K κ x y).1,mul_mul_mul_comm (σ : ℝ),← sq,hs,one_mul]
  rfl

end
end Tidal.Snapshot
