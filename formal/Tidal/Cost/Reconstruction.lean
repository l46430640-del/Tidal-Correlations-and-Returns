import Tidal.Cost.Area

open Set Filter Topology Real
namespace Tidal.Cost
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky Tidal.Data Flux

/-- Two scalar readings of one matrix in fixed curvature units. -/
def area (M : Mat) := log (clearance M)/2
def twist (M : Mat) := (3*log (clearance M) - log (weight M))/2

structure Resolves (M : Mat) (T Z E : ℝ) : Prop where
  valid : 0 < clearance M
  clock : |area M - T| ≤ E
  field : |twist M - Z| ≤ E

theorem clearance_le (M : Mat) : clearance M ≤ weight M := by
  have hw : 0 ≤ weight M := sqrt_nonneg _
  rw [← sq_le_sq₀ (clearance_nonneg _) hw,clearance_sq,Precision.square]
  have hs : 0 ≤ Precision.slack M := sqrt_nonneg _
  linarith [Precision.pos M]

theorem log_noise {x y u : ℝ} (hx : 0 < x) (hu : u < 1) (he : |y-x| ≤ u*x) :
    0 < y ∧ |log y - log x| ≤ -log (1-u) := by
  have hp := sub_pos.mpr hu
  obtain ⟨ha,hb⟩ := abs_le.mp he
  have hl : (1-u)*x ≤ y := by linarith
  have hr : (1-u)*y ≤ x := by
    have hc := mul_le_mul_of_nonneg_left hb hp.le
    linarith [mul_nonneg (sq_nonneg u) hx.le]
  have hy := (mul_pos hp hx).trans_le hl
  have h₁ := log_le_log (mul_pos hp hx) hl
  have h₂ := log_le_log (mul_pos hp hy) hr
  rw [log_mul hp.ne' hx.ne'] at h₁
  rw [log_mul hp.ne' hy.ne'] at h₂
  exact ⟨hy,abs_le.mpr ⟨by linarith,by linarith⟩⟩

variable {M N : Mat} {T Z E u : ℝ}

open scoped Matrix.Norms.Frobenius

theorem Resolves.noise (h : Resolves M T Z E) (hu : u ∈ Ico (0:ℝ) 1)
    (he : weight (N-M) ≤ u*clearance M) :
    Resolves N T Z (E - 2*log (1-u)) := by
  obtain ⟨hd,hl⟩ := log_noise h.valid hu.2 ((lipschitz N M).trans he)
  have hm : |weight N - weight M| ≤ weight (N-M) := by
    simp only [Precision.frobenius]
    exact abs_norm_sub_norm_le N M
  have hw := (log_noise (h.valid.trans_le (clearance_le M)) hu.2
    (hm.trans (he.trans (mul_le_mul_of_nonneg_left (clearance_le M) hu.1)))).2
  have ha := h.clock
  have hb := h.field
  rw [area,abs_le] at ha
  rw [twist,abs_le] at hb
  rw [abs_le] at hl hw
  refine ⟨hd,?_,?_⟩
  · rw [area,abs_le]
    constructor <;> linarith only [ha.1,ha.2,hl.1,hl.2]
  rw [twist,abs_le]
  constructor <;> linarith only [hb.1,hb.2,hl.1,hl.2,hw.1,hw.2]

theorem Resolves.limit (p : Precision.Tide M) (he : Outside (special M)) (T Z : ℝ) :
    ∃ N : Mat, Precision.Tide N ∧ weight (N-M) = clearance M ∧
      Precision.invariant N = 0 ∧ ∀ E, ¬ Resolves N T Z E := by
  obtain ⟨V,hv,h0,h,_⟩ := p.nearest he
  refine ⟨V,hv,?_,h0,?_⟩
  · rw [Precision.frobenius,norm_sub_rev,← Precision.frobenius,h,clearance]
  intro E hE
  have hh := clearance_mass V
  rw [h0,norm_zero,mul_zero] at hh
  exact (pow_pos hE.valid 2).not_ge hh.1

end
end Tidal.Cost
