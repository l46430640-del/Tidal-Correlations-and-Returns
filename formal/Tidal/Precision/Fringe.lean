import Tidal.Precision.Contrast

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix

variable {ι : Type} {s : Scale ι} {r : ι → Polar} {n H P h z q k a b σ : s.K}
  {v : ι → Velocity} {ℓ : ι → ℝ} {low : Bool}

def difference (c d : ℝ) (r : Optics.Data) :=
  if dark r then 4*d-c else d+2*c

def coefficient (M : Mat) (low : Bool) :=
  let q := shape M low
  let c := chosen low (α q) (β q)
  let d := mate low (α q) (β q)
  |d-c|/(4*difference c d (result M low))

private theorem geometry (m : Sample s r n H 0 P h z) (e : Sweep H P q k a b)
    {c d : s.K} (hc : c = a ∧ d = b ∨ c = b ∧ d = a)
    (he : (point H P h z).re = Pencil.center a b d)
    {C D : ι → ℝ} (hC : Read s C c) (hD : Read s D d) (hz : z ≠ 0)
    (ht : (n = H*c ∧ ∀ᶠ i in s.u, dark (instrument r ℓ v i low)) ∨
      (n = H*d ∧ ∀ᶠ i in s.u, ¬dark (instrument r ℓ v i low))) :
    ∃ L > 0, Read s (fun i => difference (C i) (D i) (instrument r ℓ v i low)) L ∧
      ∃ X Y W, MRead s (fun i => A (r i)) (diag X Y W) ∧ ns (X-Y) = common H P h z * L := by
  obtain ⟨hd,_,hh⟩ := positions m e hz hc
  obtain ⟨_,ha,hb⟩ := lengths e m.unit_sq hc he
  have hp := common_pos e m.unit_sq
  rcases ht with ⟨hn,hf⟩|⟨hn,hf⟩
  · refine ⟨4*d-c,pos_of_mul_pos_right (ha ▸ ns_pos.mpr (sub_ne_zero.mpr hd.xy)) hp.le,
      (((Read.four s).mul hD).sub hC).congr ?_,_,_,_,axes m e hn hh,ha⟩
    exact hf.mono fun i hi => (if_pos hi).symm
  refine ⟨d+2*c,pos_of_mul_pos_right (hb ▸ ns_pos.mpr (sub_ne_zero.mpr hd.xz)) hp.le,
    (hD.add ((Read.two s).mul hC)).congr ?_,_,_,_,axes m e hn ((add_comm ..).trans hh),hb⟩
  exact hf.mono fun i hi => (if_neg hi).symm

theorem fringe (m : Sample s r n H 0 P h z) (e : Sweep H P q k a b)
    (p : Fast s v σ) (hl : ∀ᶠ i in s.u, 0 < ℓ i)
    (hz : z ≠ 0) (he : (point H P h z).re = Pencil.center a b (mate low a b))
    (hq : Read s (fun i => shape (screen r ℓ v i) low) q) :
    Read s (fun i => Optics.amp (v i)^2 * (instrument r ℓ v i low).G) 1 ∧
    ∃ D > 0, Read s (fun i => coefficient (screen r ℓ v i) low) D ∧
      Read s (fun i => contrast (screen r ℓ v i) / Optics.amp (v i)^4) (2*D) := by
  obtain ⟨f,g,u,hs,hf,hg,hu⟩ := selectStar m e hz low he
  let c := chosen low a b
  let d := mate low a b
  have hc := options low a b
  obtain ⟨hG,hb⟩ := branch m e p hl hs hz hc hf hg hu
  obtain ⟨_,hC,hD,_⟩ := recalculate hq e.toShape low
  obtain ⟨L,hL,hR,X,Y,W,hM,hW⟩ := geometry m e hc he hC hD hz hb
  have hp := common_pos e m.unit_sq
  have hi := screen_contrast m p hl hM hW (mul_pos hp hL) (strength m e hc he)
  have hh : d ≠ c := by
    have hj := e.gaps.1.trans e.gaps.2
    cases low
    · exact hj.ne
    exact hj.ne'
  have hu := abs_pos.mpr (sub_ne_zero.mpr hh)
  refine ⟨hG,|d-c|/(4*L),by positivity,
    (hD.sub hC).abs.div ((Read.four s).mul hR) (by positivity),?_⟩
  convert hi using 1
  change 2*(|d-c|/(4*L)) = common H P h z * |d-c| / (2 * (common H P h z * L))
  field_simp
  norm_num

end
end Tidal.Precision
