import Tidal.MotionPeak.Drift
import Tidal.MotionPeak.Summit
import Tidal.Transits.Offset

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

variable {o : Orbit} {γ : ℝ → ℝ} {u : ℝ → Velocity} {a : Train} {i : ℕ}
    {t v d C δ θ : ℝ}

variable {x r l z : ℝ}

theorem center (hs : sin θ ≠ 0) (hh : |tilt x θ| ≤ 1/2) :
    |Taub.ξ x θ| ≤ 2*|tilt x θ| := by
  have hb : 1/2 ≤ |spin x θ| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    have he := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at he ⊢
    linarith only [he,angle_unit x θ]
  obtain ⟨_,hu,hv⟩ := Taub.shifted hs x
  have hl := self_le_sinh_iff.mpr (abs_nonneg (Taub.ξ x θ))
  rw [hu,tanh_eq_sinh_div_cosh,abs_div,abs_of_pos (cosh_pos _),abs_sinh]
  rw [hv,le_div_iff₀ (cosh_pos _)] at hb
  rw [← mul_div_assoc,le_div_iff₀ (cosh_pos _)]
  linarith only [hl,mul_le_mul_of_nonneg_left hb (abs_nonneg (Taub.ξ x θ))]

theorem compare_s (hx : 0 < δ) (ha : ∀ z ∈ uIcc θ l, δ ≤ |sin z|)
    (hh : |tilt x θ| ≤ 1/2) (hz : Taub.ξ z l = 0) :
    |x-z| ≤ 2*|tilt x θ|+|l-θ|/δ := by
  have hs := abs_pos.mp (hx.trans_le (ha _ left_mem_uIcc))
  have he : x-z = Taub.ξ x θ+(Taub.offset l-Taub.offset θ) := by
    unfold Taub.ξ at *
    linarith only [hz]
  rw [he]
  exact (abs_add_le ..).trans (add_le_add (center hs hh) (Transits.displacement hx ha))

theorem speed_floor (hc : Controlled a C) (ht : t ∈ arc a i) (hm : middle a i t)
    (hb : 2*thin a i ≤ a.v i) : 1 ≤ 2*|a.o.p t| * a.T i^2 := by
  have h1 := (freeze hc.tail ht hm).1
  rw [abs_sub_comm] at h1
  have he : a.v i ≤ 2*|a.o.p t| := by
    unfold Train.v at *
    linarith only [hb,(abs_sub_abs_le_abs_sub ..).trans h1]
  exact (hc.late.speed i).trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))

theorem clocks (h : Window a i t C) (hr : r ∈ arc a i) (hc : middle a i r) :
    |a.o.T t-a.o.T r| ≤ |t-r| ∧ |t-r| ≤ 2*a.T i^2*|a.o.s t-a.o.s r| := by
  have hx (x) (h' : x ∈ uIcc r t) : x ∈ arc a i ∧ middle a i x := by
    rcases mem_uIcc.mp h' with hh|hh
    · exact segment hr h.arc hc h.short hh
    exact segment h.arc hr h.short hc hh
  obtain ⟨y,hy,he⟩ := Pulse.mean (t := r) (u := t)
    (fun _ hu => a.o.dT (active (hx _ hu).1))
  obtain ⟨x,hx',hs⟩ := Pulse.mean (t := r) (u := t)
    (fun x hu => (a.o.flow x (active (hx _ hu).1)).hs)
  rw [he,hs,abs_mul,abs_mul]
  refine ⟨mul_le_of_le_one_right (abs_nonneg _) (weak h.tail (active (hx _ hy).1)).1,?_⟩
  linarith only [mul_le_mul_of_nonneg_left
    (speed_floor h.toControlled (hx _ hx').1 (hx _ hx').2 h.small) (abs_nonneg (t-r))]

end
end Tidal.MotionPeak
