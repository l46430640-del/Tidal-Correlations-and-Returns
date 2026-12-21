import Tidal.Projection.Ranks

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Projection
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open Critical (third mixed Ray)
open scoped Classical Matrix
variable {M N U V : Mat} {t c : ℂ} {x y z : ℝ}

open Turn Shadow Tidal.Frame Particle Pulse Residue Instant
open Liouville Particle.Sky Tidal.Data
variable {ι : Type} {s : Scale ι} {m n : ι → Mat} {X Y Z' : Z s.K}
  {v : ι → Velocity} {σ : s.K}

variable {a b : Z s.K}

theorem Ranked.axial (r : Ranked X Y Z' a b)
    (hl : Read s (fun i => Dial.small (m i)) (ns a))
    (hr : Read s (fun i => Dial.large (m i)) (ns b))
    (ht : Read s (fun i => power (m i^2)/power (m i)) (ns Z')) :
    Read s (fun i => if large (m i) then Dial.large (m i) else Dial.small (m i)) (ns Z') := by
  have hh := hl.add hr
  have hv := (Read.two s).mul ht
  have hg := r.gap
  rcases r.pair with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact hr.congr ((hh.lt hv (by rw [two_mul]; exact add_lt_add_left hg _)).mono fun i hi => (if_pos (show large (m i) from hi)).symm)
  exact hl.congr ((hv.lt hh (by rw [two_mul]; exact add_lt_add_right hg _)).mono fun i hi => (if_neg (show ¬large (m i) from hi.not_gt)).symm)

theorem edge (p : Fast s v σ) (h : MRead s m (diag X Y Z')) (r : Ranked X Y Z' a b) :
    Pair s (fun i => turn (v i) (m i)) (ns Z'^3/(ns a*ns X*ns b)) := by
  have h₀ := r.full
  refine ⟨?_,?_,?_⟩
  · obtain ⟨hl,hu⟩ := extremes r.pos r.lower r.upper r.narrow
    rcases r.pair with ⟨_,hz⟩|⟨_,hz⟩
    · rw [hz]; exact hu
    rw [hz]; exact hl
  · have h₃ := (original_traces p h).2.normSq
    rw [r.cubic] at h₃
    simp only [Complex.normSq_eq_norm_sq] at h₃
    have hm := (Read.ofNat s 9).mul ((axial p h r.fits).2.1.pow 3)
    have hh := quotient (u := 9*ns Z'^3) (rapid p h r.fits) (by simpa only [model,if_true] using hm)
      h₃ (by positivity)
    rwa [mul_div_mul_left _ _ (by norm_num : (9:s.K) ≠ 0)] at hh
  obtain ⟨hl,hm,hr⟩ := r.radii h
  have hd := Guard.power_limit p h
  have ht := (hl.add hr)
  have hf := Dial.detect (c := fun _ => 1) p ht hd
    (mul_pos (by norm_num) (ns_pos.mpr (sub_ne_zero.mpr r.fits.distinct)))
  let g i := turn (v i) (m i)
  have hs : Read s (fun i => Dial.small (g i)) (ns a) :=
    hl.congr (p.timelike.mono fun i hi => (Dial.rotated (Boost.orthogonal hi) _).1.symm)
  have hb : Read s (fun i => Dial.large (g i)) (ns b) :=
    hr.congr (p.timelike.mono fun i hi => (Dial.rotated (Boost.orthogonal hi) _).2.1.symm)
  have hx : Read s (fun i => Dial.middle (g i)) (ns X) :=
    hm.congr (p.timelike.mono fun i hi => (Dial.rotated (Boost.orthogonal hi) _).2.2.symm)
  have h₁ := r.axial hs hb (axial p h r.fits).2.1
  apply ((h₁.pow 3).div ((hs.mul hx).mul hb) h₀.ne').congr
  filter_upwards [hf] with i hi
  simp only [Dial.report,one_smul] at hi
  simp only [g,estimate,shape,if_pos hi]

end
end Tidal.Projection
