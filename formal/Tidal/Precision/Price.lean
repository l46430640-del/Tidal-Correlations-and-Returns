import Tidal.Precision.Scale

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky Tidal.Data

open Flux
variable {ι : Type} {l : Filter ι} {b : Train} {a : Mark} {p : ℝ → Plane}
  {C δ : ℝ} {t : ι → ℝ} {j : ι → ℕ} {W : ι → Mat} {T : ι → ℝ}

def Price (l : Filter ι) (o : Orbit) (t : ι → ℝ) (W : ι → Mat) :=
  ∀ ε > (0:ℝ), ∀ᶠ i in l, 0 < radius (W i) ∧
    |log (radius (W i)) + 4*o.T (t i) - 2*log (o.φ (t i))| ≤ ε*Xi (o.T (t i))

variable {o : Orbit}

theorem log_price {s : Scale ι} {y : s.K} (hp : 0 < y)
    (h : Read s (fun i => radius (W i) / scaleAt o (t i)) y)
    {ε : ℝ} (hε : 0 < ε)
    (hx : ∀ᶠ i in s.u, o.a ≤ t i ∧ s.height i ≤ 8*Xi (o.T (t i))) :
    ∀ᶠ i in s.u, 0 < radius (W i) ∧
      |log (radius (W i)) + 4*o.T (t i) - 2*log (o.φ (t i))| ≤ ε*Xi (o.T (t i)) := by
  have hb : 0 < ε/8 := by positivity
  filter_upwards [h.positive hp,h.finite _ hb,h.ratio hp.ne' _ hb,hx] with i hi hu hl ht
  have hs := scale_pos ht.1
  have hd : 0 < radius (W i) := by simpa only [zero_mul] using (lt_div_iff₀ hs).mp hi
  rw [abs_of_pos hi,← log_le_iff_le_exp hi] at hu
  rw [abs_of_pos hi,← lt_log_iff_exp_lt hi] at hl
  have he : log (radius (W i) / scaleAt o (t i)) =
      log (radius (W i)) + 4*o.T (t i) - 2*log (o.φ (t i)) := by
    rw [log_div hd.ne' hs.ne',scaleAt,log_mul (pow_ne_zero _ (o.rpos ht.1).ne')
      (pow_ne_zero _ (o.φpos ht.1).ne'),log_pow,log_pow,Orbit.T]
    push_cast
    ring
  rw [← he]
  have hw := mul_le_mul_of_nonneg_left ht.2 hε.le
  exact ⟨hd,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem price (r : Series b p C δ l j t) (w : Traveller b.o a p C) :
    Price l b.o t (fun i => imageAt b a p (t i)) := by
  intro ε hε
  apply ultra
  intro u hu
  have ht := (forward r.late).mono_left hu
  have g := visit ht (r.wide.filter_mono hu)
  obtain ⟨_,hy,hm⟩ := calibrated w g (r.event.filter_mono hu) r.positive (r.buffer.filter_mono hu)
  refine log_price hy hm hε ?_
  filter_upwards [g.window,ht.eventually (eventually_gt_atTop 8),
    ht.eventually (Selection.log_dominated 5 (256*C))] with i hi h₁ h₂
  unfold current at h₁ h₂
  change b.o.a ≤ t i ∧ Xi (b.T (j i)) ≤ _
  refine ⟨?_,compare_area ?_ ?_ ?_⟩
  · exact active hi.arc
  all_goals linarith only [(abs_le.mp hi.area).1,(abs_le.mp hi.area).2,h₂,h₁]

theorem Price.congr {N : ι → Mat} (h : Price l o t W)
    (he : ∀ᶠ i in l, radius (N i) = radius (W i)) : Price l o t N := by
  intro ε hε
  filter_upwards [he,h ε hε] with i hi hp
  rwa [hi]

theorem geodesic_price {θ : ℝ → ℝ} {v : ℝ → Velocity} {c : ℝ} (hv : Geodesic b.o θ v)
    (r : Series b (Particle.reduce b.o θ v) C δ l j t)
    (hm : moving b.o c (θ 0) (v 0)) :
    Price l b.o t (fun i => matrix b.o θ v (t i)) := by
  refine (price r (represent r.controlled.tail hv hm)).congr ?_
  filter_upwards [r.arc] with i hi
  exact congrArg radius (image_eq hv c (hv.zero.ge.trans (active hi))).symm

end
end Tidal.Precision
