import Tidal.Latitude.Quotient

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Latitude
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}

open Sharp
variable {m : Core ℝ} {r : Polar}

theorem axis_reading (p : m.Valid) (h : (m.P:ℂ)*Tides.phase r = -↑|m.P|) :
    modelValue m r = ↑(Ranks.Kasner m.q) := by
  have he : (m.P:ℂ)*Tides.phase r = -(2*(m.H:ℂ)*m.k) := by
    rw [h,Core.k]
    have hp := (Complex.ofReal_ne_zero.mpr p.pos.ne')
    push_cast
    field_simp
  have hw (c : ℝ) : wing m r c = -(2*(m.H:ℂ)*m.P)*(m.k+c) := by
    unfold wing
    linear_combination ↑m.P*he
  have hl : large m r = (m.q:ℂ)*Sharp.small m r := by
    have hh : (m.β:ℂ)*m.q = m.k := by exact_mod_cast p.sweep.second
    rw [large,Sharp.small,hw,hw,p.sweep.first,Complex.ofReal_mul]
    linear_combination (2*(m.H:ℂ)*m.P)*hh
  have hn : Sharp.small m r ≠ 0 := by
    have h1 := Complex.ofReal_ne_zero.mpr p.pos.ne'
    have h2 := Complex.ofReal_ne_zero.mpr p.sweep.nz
    have h3 := Complex.ofReal_ne_zero.mpr (add_pos p.sweep.radius p.sweep.positive).ne'
    rw [Complex.ofReal_add] at h3
    rw [Sharp.small,hw]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2)) h3
  have hu : (1:ℂ)+m.q*(1+(m.q:ℂ)) ≠ 0 := by
    have hh := zero_lt_one.trans p.sweep.ordered
    exact_mod_cast (by positivity : (1:ℝ)+m.q*(1+m.q) ≠ 0)
  have hi : modelI m r = Sharp.small m r^2*(1+m.q*(1+(m.q:ℂ))) := by
    unfold modelI Pencil.pair
    rw [hl]
    ring
  have hj : modelJ m r = -(Sharp.small m r^3)*m.q*(1+(m.q:ℂ)) := by
    unfold modelJ Pencil.prod
    rw [hl]
    ring
  rw [modelValue,Pencil.index,hi,hj,Ranks.Kasner]
  push_cast
  field_simp

theorem axis_phase (h : sense a i t θ) :
    ((origin a i).P:ℂ)*Tides.phase (pose a.o t θ) = -↑|(origin a i).P| := by
  obtain ⟨hh,hz⟩ := tilt_axis h.2.1 (a.o.s t)
  rw [show Tides.phase (pose a.o t θ) = ↑(-dir a i) by
    apply Complex.ext <;> simp [Tides.phase,pose,hz,hh,h.1]]
  rw [← Complex.ofReal_mul,← Complex.ofReal_neg,mul_neg,mul_comm]
  exact congrArg Complex.ofReal (congrArg Neg.neg (orientation a i).2.1)

end
end Tidal.Latitude
