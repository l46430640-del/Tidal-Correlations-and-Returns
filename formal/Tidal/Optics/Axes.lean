import Tidal.Optics.Power

open Set Filter Topology Real
namespace Tidal.Optics
noncomputable section
open Turn Tidal.Frame Tides Particle Spectral Residue
open scoped Matrix Classical

/-! In the free-fall limit we need to know which root lies
on the transverse axis. The exponentially small twist at the
crossing permits reading the diagonal entries without a rotation. -/

variable {ι : Type} {s : Scale ι} {r : ι → Polar} {n H P h z q k a b σ : s.K}
  {v : ι → Velocity} {ℓ : ι → ℝ} {f g u : ι → ℂ}

theorem identify (m : Sample s r n H 0 P h z) (e : Sweep H P q k a b) :
    n = H*a ∨ n = H*b := by
  have hp : (n-H*a)*(n-H*b) = 0 := by
    have hm := m.energy
    linear_combination -hm/4 + e.equation/4 - n*H*e.sum
  exact (mul_eq_zero.mp hp).imp sub_eq_zero.mp sub_eq_zero.mp

theorem mtx {D : s.K} (m : Sample s r n H D P h z) :
    MRead s (fun i => A (r i))
      (Matrix.of (pencil ⟨cx n,cx H,cx D,cx P,cx 0,cx 0,unit h z⟩).entry) := by
  have hn := m.rn.cast
  have hh := m.rH.cast
  have hd := m.rD.cast
  have hp := m.rP.cast
  have hj := m.rJ.cast
  have hc := m.rC.cast
  have ha := m.angle
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [A,data,pencil,Matrix.of_apply,Sym.entry] <;> in_residue

theorem axes (m : Sample s r n H 0 P h z) (e : Sweep H P q k a b)
    {u w : s.K} (hn : n = H*u) (hw : u+w = 1) :
    MRead s (fun i => A (r i))
      (diag (leading H P h z a b) (side H P h z w) (side H P h z u)) := by
  have hs : cx a+cx b = 1 := by rw [← map_add,e.sum,map_one]
  have hu : cx u+cx w = 1 := by rw [← map_add,hw,map_one]
  convert mtx m using 1
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [diag,Sym.entry,pencil,leading,side,hn,e.axis]
  · linear_combination 2*cx H*cx P*hs + 2*e.axis h z
  · linear_combination -2*cx H*cx P*hu
  ring

theorem power_of (m : Sample s r n H 0 P h z) (p : Fast s v σ) (hl : ∀ᶠ i in s.u, 0 < ℓ i)
    {x y w : Z s.K} (hm : MRead s (fun i => A (r i)) (diag x y w)) (hxy : x ≠ y) :
    Read s (fun i => balance (Boost.rest (r i) (ℓ i) (v i))) 1 := by
  have hu : unit h z ≠ 0 := ns_pos.mp (by rw [ns_eq]; exact m.unit_sq.symm ▸ one_pos)
  have he : unit h z • diag x y w = diag (unit h z*x) (unit h z*y) (unit h z*w) := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [diag]
  have hh := hm.smul m.angle
  rw [he] at hh
  refine (p.power hh ((mul_right_inj' hu).not.mpr hxy)).congr ?_
  filter_upwards [m.valid,hl] with i hi ht using (balance_eq hi ht (v i)).symm

theorem equal_power (m : Sample s r n H 0 P h z) (e : Sweep H P q k a b)
    (p : Fast s v σ) (hl : ∀ᶠ i in s.u, 0 < ℓ i) (hz : z ≠ 0) :
    Read s (fun i => balance (Boost.rest (r i) (ℓ i) (v i))) 1 := by
  have hs := distinct e m.unit_sq hz
  rcases identify m e with hn|hn
  · exact power_of m p hl (axes m e hn e.sum) hs.xy
  exact power_of m p hl (axes m e hn ((add_comm ..).trans e.sum)) hs.xz

end
end Tidal.Optics
