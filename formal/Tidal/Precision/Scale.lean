import Tidal.Precision.Frame

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky Tidal.Data

variable {ι : Type} {l : Filter ι} {b : Train} {a : Mark} {p : ℝ → Plane}
  {C δ : ℝ} {t : ι → ℝ} {j : ι → ℕ} {W : ι → Mat} {T : ι → ℝ}
variable {s : Scale ι} {o : Orbit}

theorem cone_value {θ : ι → ℝ} {z : s.K} (hz : z ≠ 0)
    (h : Read s (fun i => spin (o.s (t i)) (θ i)) z)
    (hd : 0 < δ) (he : ∀ᶠ i in s.u, δ ≤ |sin (θ i)|) :
    ∃ y > 0, Read s (fun i => cone (o.s (t i)) (θ i)) y := by
  obtain ⟨d,hw⟩ := bounded (Read.one s) (f := fun i => sin (θ i)) (.of_forall fun _ => abs_sin_le_one _)
  have hg := hw.div h hz
  have hc : Read s (fun i => cone (o.s (t i)) (θ i)) (d/z) := by
    refine hg.congr ?_
    filter_upwards [he] with i hi
    have hn := abs_pos.mp (hd.trans_le hi)
    rw [spin,div_div_eq_mul_div,mul_div_cancel_left₀ _ hn]
  exact ⟨_,lt_of_lt_of_le (Read.nn hd) ((Read.const s _).le hc
    (he.mono fun _ hi => hi.trans (cone_lower ..))),hc⟩

def scaleAt (o : Orbit) (t : ℝ) := o.R t ^ 4 * o.φ t ^ 2

theorem scale_pos {t : ℝ} (h : o.a ≤ t) : 0 < scaleAt o t :=
  mul_pos (pow_pos (o.rpos h) _) (pow_pos (o.φpos h) _)

theorem scale_id {t : ℝ} (h : o.a ≤ t) (d : ℝ) :
    d/scaleAt o t = (d/Optics.amp (Particle.velocity o a p t)^4) *
      (cone (o.s t) (p t 0)^2 / packet o a p t ^ 4) := by
  have he : Optics.amp (Particle.velocity o a p t) = base o t (p t 0)/packet o a p t := by
    change 1/(packet o a p t/base o t (p t 0)) = _
    rw [one_div,inv_div]
  have hf : (base o t (p t 0))^4 = scaleAt o t * cone (o.s t) (p t 0)^2 := by
    rw [show 4 = 2*2 by decide, pow_mul,Duration.base_sq h]
    simp only [scaleAt,Sky.F,Particle.back]
    ring
  have hb : 0 < packet o a p t := W_pos _ _ _ (back_good h)
  have hc := cone_pos (o.s t) (p t 0)
  have hs := scale_pos h
  rw [he,div_pow,hf]
  field_simp

theorem calibrated (w : Traveller b.o a p C) (r : Visit s b j t C)
    (he : ∀ᶠ i in s.u, event (sampleAt b p (t i)))
    (hd : 0 < δ) (hb : ∀ᶠ i in s.u, δ ≤ |sin (p (t i) 0)|) :
    ∃ y > 0, Read s (fun i => radius (imageAt b a p (t i))/scaleAt b.o (t i)) y := by
  obtain ⟨D,hD⟩ := crossing w r he
  obtain ⟨x,h,z,n,hv,hm,hr⟩ := r.read p
  obtain ⟨m,hp,hw⟩ := w.energy hr hr.initial
  obtain ⟨u,hu,hc⟩ := cone_value (o := b.o) (t := t) (θ := fun i => p (t i) 0)
    (hv.nonzero he) hm.rz hd hb
  have hd' := hD.positive
  refine ⟨D*(u^2/m^4),by positivity,
    (hD.limit.mul ((hc.pow 2).div (hw.pow 4) (by positivity))).congr ?_⟩
  filter_upwards [r.starts] with i hi using (scale_id (a := a) (p := p) hi.active _).symm

end
end Tidal.Precision
