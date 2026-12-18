import Tidal.Cost.Window

open Set Filter Topology Real
namespace Tidal.Cost
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky Tidal.Data Flux

variable {ι : Type} {l : Filter ι} {s : Scale ι} {b : Train}
  {t : ι → ℝ} {j : ι → ℕ} {C δ : ℝ} {p : ℝ → Plane} {a : Mark}

/-- The size of a positive quantity lies between powers of T provided
it is nonzero at every intermediate scale. -/
theorem polynomial (g : Series b p C δ l j t) {f : ι → ℝ}
    (hf : ∀ s : Scale ι, ↑s.u ≤ l → Visit s b j t C → ∃ y > 0, Read s f y) :
    ∃ K > 0, ∀ᶠ i in l, 0 < f i ∧ |log (f i)| ≤ K*log (b.o.T (t i)) := by
  have ht := forward g.late
  have hp : ∀ᶠ i in l, 0 < f i := by
    apply ultra
    intro u hu
    obtain ⟨_,hy,h⟩ := hf _ hu (visit (ht.mono_left hu) (g.wide.filter_mono hu))
    exact h.positive hy
  have hl : ∃ K > 0, ∀ᶠ i in l, |log (f i)| ≤ K*log (b.T (j i)) := by
    refine logarithmic (f := fun i => log (f i)) ht ?_
    intro s hu hx hv
    obtain ⟨y,hy,h⟩ := hf s hu (resize g hu hx hv)
    filter_upwards [h.positive hy,h.finite (1/2) (by norm_num),h.ratio hy.ne' 1 one_pos,
      s.top.eventually (eventually_gt_atTop 0)] with i hi ha hb hh
    rw [abs_of_pos hi,← log_le_iff_le_exp hi] at ha
    rw [abs_of_pos hi,← lt_log_iff_exp_lt hi] at hb
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  obtain ⟨K,hK,hk⟩ := hl
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [hp,hk,g.wide,ht.eventually (eventually_gt_atTop 4),
    ht.eventually (Selection.log_dominated 5 (256*C))] with i hi he hw h₀ h₁
  unfold current at h₀ h₁
  have h₂ : b.T (j i) ≤ 2*b.o.T (t i) := by linarith only [h₁,(abs_le.mp hw.area).1]
  have h₃ : 0 < b.o.T (t i) := by linarith
  have h₄ : log (b.T (j i)) ≤ 2*log (b.o.T (t i)) := by
    rw [← show ((2:ℕ):ℝ) = 2 by norm_num,← log_pow]
    exact log_le_log (by linarith) (by nlinarith)
  exact ⟨hi,he.trans (by linarith only [mul_le_mul_of_nonneg_left h₄ hK.le])⟩

/-- Logarithmic, rather than merely o(T/log² T), cost of the
algebraic prefactor at both cuts of the speciality index. -/
theorem price (g : Series b p C δ l j t) (w : Traveller b.o a p C) :
    ∃ K > 0, ∀ᶠ i in l, let d := Precision.radius (imageAt b a p (t i))
      0 < d ∧ |log d + 4*b.o.T (t i) - 2*log (b.o.φ (t i))| ≤ K*log (b.o.T (t i)) := by
  have he := polynomial g (f := fun i =>
      Precision.radius (imageAt b a p (t i))/Precision.scaleAt b.o (t i))
    fun _ hu h => Precision.calibrated w h (g.event.filter_mono hu)
      g.positive (g.buffer.filter_mono hu)
  obtain ⟨K,hK,h⟩ := he
  refine ⟨K,hK,?_⟩
  filter_upwards [g.arc,h] with i hi hl
  have ht := active hi
  have hp := Precision.scale_pos ht
  have hd := (lt_div_iff₀ hp).mp hl.1
  rw [zero_mul] at hd
  have hh := hl.2
  rw [log_div hd.ne' hp.ne',Precision.scaleAt,log_mul (pow_ne_zero _ (b.o.rpos ht).ne')
    (pow_ne_zero _ (b.o.φpos ht).ne'),log_pow,log_pow] at hh
  push_cast at hh
  refine ⟨hd,?_⟩
  unfold Orbit.T
  convert! hh using 2
  ring

end
end Tidal.Cost
