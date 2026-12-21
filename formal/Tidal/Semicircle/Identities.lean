import Tidal.Semicircle.Tensors

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Semicircle
noncomputable section
open scoped NNReal

open Real Turn
variable {o : Orbit} {t u v x y c s a b η d H W θ : ℝ}

open Shadow Pulse
variable {w : Train} {i j : ℕ}

open Tidal.Frame Tides Expansion
variable {r : Polar} {p : Fin 8 → ℝ}

variable {w' : Coordinates} {h z N : ℝ}
open Matrix

def energies (a Z : ℂ) := ![Z*(1-2*Z),Z*(Z-(1-a)),Z*(Z-a)]

theorem model_rate (hc : c^2+s^2 = 1) (a v h z : ℝ) :
    expansion (entries (ideal c s a (1-a) v h z)) =
      Prism.back c s (Prism.triple a (v*h/2)) := by
  let y := v*h/2
  have he : Prism.triple a y = ![y,-y+1*a,-y+1*(1-a)] := by
    simp [Prism.triple,sub_eq_neg_add]
  rw [show v*h/2 = y from rfl,he,Prism.resolve hc]
  ext m n
  fin_cases m <;> fin_cases n <;> simp [entries,ideal,density,twist,expansion,space,gamma,
    tr,Polar.rates,y] <;> ring

theorem model_light (hc : c^2+s^2 = 1) (a v h z : ℝ) :
    light (ideal c s a (1-a) v h z) =
      Prism.back (c:ℂ) s (energies a (↑v*(⟨h,z⟩:ℂ)/2)) := by
  let Z := ↑v*(⟨h,z⟩:ℂ)/2
  let d := Z*(Z-1)
  have he : energies a Z = ![Z*(1-2*Z),d+Z*a,d+Z*(1-a)] := by
    funext m
    fin_cases m <;> simp [energies,d] <;> ring
  have hu : (c:ℂ)^2+(s:ℂ)^2 = 1 := by exact_mod_cast hc
  rw [show ↑v*(⟨h,z⟩:ℂ)/2 = Z from rfl,he,Prism.resolve hu]
  ext1 m n
  fin_cases m <;> fin_cases n <;>
    simp [light,entries,ideal,Tides.phase,A,data,pencil,Sym.entry,density,twist,d,Z] <;> ring

theorem read_rate (H : ℝ) (r : Polar) :
    expansion (entries (read H r)) = H⁻¹ • expansion r := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [entries,read,expansion,space,gamma,tr,Polar.rates] <;> ring

theorem read_matrix (H : ℝ) (r : Polar) :
    A (entries (read H r)) = ((H:ℂ)^2)⁻¹ • A r := by
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp [entries,read,A,data,pencil,Tides.phase,Sym.entry] <;> ring

theorem read_light (hr : r.valid) (hl : 0 < x) (H : ℝ) :
    light (read H r) = ((x:ℂ)^2/(H:ℂ)^2) • physical r x := by
  have hl' := Complex.ofReal_ne_zero.mpr hl.ne'
  rw [light,read_matrix,physical_eq hr,smul_smul,smul_smul,
    show Tides.phase (entries (read H r)) = Tides.phase r from rfl]
  congr 1
  rw [div_eq_mul_inv ((x:ℂ)^2),mul_comm ((x:ℂ)^2),mul_assoc,
    ← mul_assoc ((x:ℂ)^2),mul_inv_cancel₀ (pow_ne_zero _ hl'),one_mul,mul_comm]

end
end Tidal.Semicircle
