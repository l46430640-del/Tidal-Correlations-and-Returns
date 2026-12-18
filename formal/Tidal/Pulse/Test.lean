import Tidal.Pulse.View

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

/-! Isolate the cuts by three levels of the projected polarization.
Only the first two levels are used when the era continues. -/

namespace Core
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def mid (x : Core R) := (x.first+min x.last x.k)/2
def stop (x : Core R) := (x.last+x.k)/2
def rising (x : Core R) (v : R) := x.P*v/(2*x.H)

namespace Valid
variable {x : Core R} (e : Valid x)
include e

theorem split : 0 < x.first ∧ x.first < x.mid ∧ x.mid < x.k ∧ x.mid < x.last := by
  have he : x.first < min x.last x.k := lt_min e.sweep.centers.2.2 e.sweep.centers.2.1
  have hl : x.first < x.mid := by unfold mid; linarith only [he]
  have hu : x.mid < min x.last x.k := by unfold mid; linarith only [he]
  exact ⟨e.sweep.centers.1,hl,hu.trans_le (min_le_right ..),hu.trans_le (min_le_left ..)⟩

theorem plus (hq : x.q < 2) : x.last < x.stop ∧ x.stop < x.k := by
  have he : x.last < x.k := e.sweep.end_era hq
  unfold stop
  constructor <;> linarith only [he]

theorem inland {h z : R} (hu : h^2+z^2 = 1) (hl : 0 ≤ x.y h) (hr : x.y h < x.k) : z ≠ 0 := by
  intro hz
  rw [hz,zero_pow (by decide : 2 ≠ 0),add_zero] at hu
  have he : |x.y h| = x.k := by
    unfold y k
    rw [abs_div,abs_mul,abs_of_pos (mul_pos two_pos e.pos)]
    rcases sq_eq_one_iff.mp hu with h1|h1 <;> simp [h1]
  rw [abs_of_nonneg hl] at he
  exact hr.ne he

theorem crosses {z : R} (hz : z ≠ 0) : 0 < x.rising (x.P*z*z) := by
  have h := mul_pos (sq_pos_of_ne_zero e.sweep.nz) (sq_pos_of_ne_zero hz)
  apply div_pos _ (mul_pos two_pos e.pos)
  linarith only [h]

end Valid
end Core

def rateY (x : Core ℝ) (r : Polar) (v : ℝ) := x.rising (omega r v*r.ζ)

variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ} {C : ℝ}
variable {t θ v : ι → ℝ} {x : Core s.K} {h z : s.K}

theorem Anchor.read_mid (m : Anchor s a j x) :
    Read s (fun i => (origin (a i) (j i)).mid) x.mid := by
  apply Read.half
  apply m.positions.1.add
  have hl := m.positions.2
  have hk := m.read_k
  rcases m.threshold.lt_or_gt with h|h
  · have hi : x.last < x.k := m.sweep.end_era h
    rw [min_eq_left hi.le]
    exact hl.congr ((hl.lt hk hi).mono fun _ hu => (min_eq_left hu.le).symm)
  have hi : x.k < x.last := m.sweep.no_era h
  rw [min_eq_right hi.le]
  exact hk.congr ((hk.lt hl hi).mono fun _ hu => (min_eq_right hu.le).symm)

theorem Anchor.read_stop (m : Anchor s a j x) :
    Read s (fun i => (origin (a i) (j i)).stop) x.stop :=
  (m.positions.2.add m.read_k).half

theorem View.positive_speed (p : View s a j x t θ h z) (hv : ∀ᶠ i in s.u, |v i| ≤ 1) (hz : z ≠ 0) :
    ∀ᶠ i in s.u, 0 < rateY (origin (a i) (j i)) (atPoint a t θ i) (v i) := by
  obtain ⟨_,_,m⟩ := p.near hz
  exact ((p.P.mul ((m.speed hv).mul p.im)).div ((Read.two s).mul p.H)
    (mul_pos two_pos p.pos).ne').positive (p.crosses hz)

theorem View.imag (p : View s a j x t θ h z) (hz : z ≠ 0)
    (he : ∀ᶠ i in s.u, signal (atPoint a t θ i) = 0) :
    ∀ᶠ i in s.u, (S (atPoint a t θ i)).im = 0 := by
  obtain ⟨_,_,m⟩ := p.near hz
  filter_upwards [he,(m.rP.mul p.im).nonzero (mul_ne_zero p.sweep.nz hz)] with i hi hp
  exact (mul_eq_zero.mp hi).resolve_left hp

end
end Tidal.Pulse
