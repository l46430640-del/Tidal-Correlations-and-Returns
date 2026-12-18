import Tidal.Precision.Triangle

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix

variable {ι : Type} {s : Scale ι} {r : ι → Polar} {n H P h z q k a b σ : s.K}
  {v : ι → Velocity} {ℓ : ι → ℝ} {low : Bool}
variable {X Y D : Z s.K}

theorem scale_contrast {c : ℂ} (hc : c ≠ 0) (M : Mat) :
    contrast (c • M) = contrast M := by
  rw [contrast,invariant_smul,power_smul,norm_mul,norm_pow,
    mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hc)),contrast]

theorem reduced {r : Polar} {ℓ : ℝ} {v : Velocity}
    (hr : r.valid) (hl : 0 < ℓ) (hv : v.unit) :
    contrast (Boost.rest r ℓ v) =
      2*‖quad (data r)‖/power (turn v (A r)) := by
  have ha : invariant (turn v (A r)) = 2*quad (data r) := by
    rw [invariant,turn,Gauge.rotate (Boost.orthogonal hv),Matrix.trace_mul_cycle,
      Boost.orthogonal hv,one_mul,A,(invariants _ (Tides.trace _)).1]
    rfl
  have he : Boost.rest r ℓ v = factor r ℓ • turn v (A r) := by
    rw [Boost.rest,physical_eq hr,Matrix.mul_smul,Matrix.smul_mul]
    rfl
  rw [he,scale_contrast (factor_ne hr hl),contrast,ha,norm_mul,Complex.norm_ofNat]

theorem screen_contrast (m : Sample s r n H 0 P h z)
    (p : Fast s v σ) (hl : ∀ᶠ i in s.u, 0 < ℓ i) {l w : s.K}
    (hu : MRead s (fun i => A (r i)) (diag X Y D)) (hm : ns (X-Y) = l) (hp : 0 < l)
    (ht : Read s (fun i => ‖quad (data (r i))‖) w) :
    Read s (fun i => contrast (screen r ℓ v i) / Optics.amp (v i)^4) (w/(2*l)) := by
  have hw := (p.reduce hu).power
  rw [sheet p.light,total_wave p.light,hm] at hw
  have hc := ((Read.two s).mul ht).div hw (show 4*l ≠ 0 by positivity)
  rw [show 2*w/(4*l)= w/(2*l) by ring] at hc
  refine hc.congr ?_
  filter_upwards [m.valid,p.timelike,hl] with i hr hv hℓ
  rw [screen,reduced hr hℓ hv,attenuate,power_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← pow_mul,← div_div]
  ring

theorem strength (m : Sample s r n H 0 P h z) (e : Sweep H P q k a b)
    {c d : s.K} (hc : c = a ∧ d = b ∨ c = b ∧ d = a)
    (he : (point H P h z).re = Pencil.center a b d) :
    Read s (fun i => ‖quad (data (r i))‖) (common H P h z*|d-c|) := by
  obtain ⟨hi,_⟩ := m.tide e (v := fun _ => 0) (.of_forall fun _ => by norm_num)
  obtain ⟨t,ht,ht₀,ht₂⟩ := hi.norm
  have hl := (lengths e m.unit_sq hc he).1
  have hh := common_pos e m.unit_sq
  rwa [← (sq_eq_sq₀ ht₀ (mul_nonneg hh.le (abs_nonneg _))).mp (ht₂.trans hl)]

end
end Tidal.Precision
