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

theorem Ranked.slack (r : Ranked X Y Z' a b) (h : MRead s m (diag X Y Z')) :
    ∃ d, Read s (fun i => slack (m i)) d ∧ 0 ≤ d ∧ d ≤ ns a+ns X+ns b ∧
      d^2 = (ns a+ns X+ns b)^2-ns (X^2+Y^2+Z'^2) := by
  have hp := power_read h
  rw [r.sum] at hp
  have hq := (quadratic_read h).normSq
  simp only [Complex.normSq_eq_norm_sq] at hq
  have hr := (hp.pow 2).sub hq
  obtain ⟨d,hd,hu,he⟩ := hr.sqrt (.of_forall fun i => by rw [← slack_sq];exact sq_nonneg _)
  refine ⟨d,hd,hu,?_,he⟩
  have hp' := (strict r.fits).1
  rw [r.sum] at hp'
  exact (sq_le_sq₀ hu hp'.le).mp (he.trans_le (sub_le_self _ (ns_nonneg _)))

theorem centered (h : MRead s m (diag X Y Z')) (r : Ranked X Y Z' a b) {d : s.K}
    (hd : 0 ≤ d) (hu : d ≤ ns a+ns X+ns b)
    (he : d^2 = (ns a+ns X+ns b)^2-ns (X^2+Y^2+Z'^2)) :
    Pair s m (((ns a+ns X+ns b+d)/6)^3/(ns a*ns X*ns b)) := by
  have h₀ := r.full
  have hp := power_read h
  rw [r.sum] at hp
  have hg := (strict r.fits).2
  rw [r.sum] at hg
  refine ⟨central r.pos r.lower r.upper r.narrow hd hu,?_,?_⟩
  · obtain ⟨w,hw,hw',_,hw₂⟩ := r.slack h
    rw [(sq_eq_sq₀ hw' hd).mp (hw₂.trans he.symm)] at hw
    have hb := (hp.add hw).div (Read.two s) two_ne_zero
    have hm := (cubic_read h).normSq
    simp only [Complex.normSq_eq_norm_sq,r.cubic] at hm
    have hh := quotient (u := ((ns a+ns X+ns b+d)/2)^3/3) (quiet h r.fits)
      (by simpa only [model,base,if_false] using (hb.pow 3).div (Read.ofNat s 3) (by norm_num))
      hm (by positivity)
    rw [show ((ns a+ns X+ns b+d)/2)^3/3/(9*(ns a*ns X*ns b)) =
        ((ns a+ns X+ns b+d)/6)^3/(ns a*ns X*ns b) from by ring] at hh
    exact hh
  obtain ⟨hl,hm,hr⟩ := r.radii h
  have hv := (hl.add hm).add hr
  have hf := hp.lt ((Read.two s).mul (hl.add hr)) (by
    rw [two_mul]
    exact add_lt_add_of_le_of_lt (add_le_add le_rfl r.upper) (lt_add_of_pos_left _ r.pos))
  have hc := (((hr.sub hm).pow 2).add ((hm.sub hl).pow 2)).add ((hr.sub hl).pow 2)
  have ht := (hv.pow 2).sub ((Read.two s).mul hc)
  rw [← r.gap_eq] at ht
  obtain ⟨u,hs,hs',hs₂⟩ := ht.sqrt ((ht.positive (sub_pos.mpr hg)).mono fun _ hi => hi.le)
  rw [(sq_eq_sq₀ hs' hd).mp (hs₂.trans he.symm)] at hs
  apply ((((hv.add hs).div (Read.ofNat s 6) (by norm_num)).pow 3).div
    ((hl.mul hm).mul hr) h₀.ne').congr
  filter_upwards [hf] with i hi
  simp only [estimate,shape,if_neg (show ¬ Dial.fast (m i) from hi.not_ge)]

end
end Tidal.Projection
