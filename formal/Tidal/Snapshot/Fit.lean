import Tidal.Snapshot.Forward
import Tidal.Snapshot.Decode

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Snapshot
noncomputable section
open scoped NNReal

open Real Tidal.Frame Tides
open scoped ComplexConjugate Classical
variable {k t u v w x y d θ σ ρ : ℝ} {z : ℂ} {M : Mat}

variable {r : Polar}

namespace Exposure
variable (h : Exposure M r k ρ) (hs : phase M = ↑σ*Tides.phase r)
include h hs

theorem first_row :
    turn M 0 2 = Complex.ofReal ((input r k ρ σ).ν*(input r k ρ σ).d*(input r k ρ σ).j) ∧
    turn M 1 2 = Complex.ofReal (-((input r k ρ σ).ν*(input r k ρ σ).d*(input r k ρ σ).u)) := by
  have hp : (ρ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.speed.ne'
  constructor <;> rw [h.entries hs] <;>
    simp [input,A,pencil,data,Sym.entry] <;> field_simp

theorem matrix (hu : σ^2 = 1) :
    turn M 0 1 = (input r k ρ σ).left ∧
    turn M 1 1 = (input r k ρ σ).middle ∧
    turn M 2 2 = (input r k ρ σ).last := by
  have hp : (ρ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.speed.ne'
  have he : (ρ:ℂ)^2 = (r.J:ℂ)^2+(r.P:ℂ)^2 := by rw [add_comm]; exact_mod_cast h.energy
  rw [h.entries hs,h.entries hs,h.entries hs]
  rcases sq_eq_one_iff.mp hu with rfl|rfl <;>
    simp [Data.left,Data.middle,Data.last,input,A,Sym.entry,pencil,data] <;>
    refine ⟨?_,?_,?_⟩ <;> field_simp
  all_goals first | ring1 | (rw [he]; ring1)

theorem fit (hu : σ^2 = 1) : Fits M (input r k ρ σ) := by
  obtain ⟨hz,hp,hb,he⟩ := h.normalized hu
  obtain ⟨hj,hv⟩ := h.first_row hs
  obtain ⟨hl,hm,hr⟩ := h.matrix hs hu
  exact ⟨hs,hz,hp,mul_pos h.scale (sq_pos_of_pos h.speed),div_pos h.twist h.speed,hb,
    div_pos h.valid.1 h.speed,he,hj,hv,hl,hm,hr⟩

omit hs in
theorem read : ∃ σ : ℝ, σ^2 = 1 ∧ decode M = input r k ρ σ := by
  obtain ⟨_,σ,hu,hs⟩ := h.polar
  exact ⟨σ,hu,(h.fit hs hu).exact_data⟩

end Exposure

end
end Tidal.Snapshot
