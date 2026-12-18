import Tidal.Precision.Stable

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky Tidal.Data

variable {ι : Type} {l : Filter ι} {b : Train} {a : Mark} {p : ℝ → Plane}
  {C δ : ℝ} {t : ι → ℝ} {j : ι → ℕ} {W : ι → Mat} {T : ι → ℝ}
variable {s : Scale ι}

theorem extra {V : ι → Mat} {u : ι → ℝ} {D : s.K} (h : Model s V u D)
    {ε : ℝ} (hε : 0 < ε) :
    Read s (fun i => radius (V i)^(1+ε)/u i^4) 0 := by
  obtain ⟨a,ha,hh⟩ := small_iff.mp h.small
  have hw : Read s (fun i => radius (V i)^ε) 0 := by
    apply small_iff.mpr
    refine ⟨a*ε,mul_pos ha hε,?_⟩
    filter_upwards [hh,h.positive_pair] with i hi hp
    rw [abs_of_pos hp.1] at hi
    rw [abs_of_pos (rpow_pos_of_pos hp.1 _)]
    refine (rpow_le_rpow hp.1.le hi hε.le).trans_eq ?_
    rw [← Real.exp_mul]
    congr 1
    ring
  have hd := h.limit.mul hw
  rw [mul_zero] at hd
  refine hd.congr ?_
  filter_upwards [h.positive_pair] with i hi
  rw [rpow_add hi.1,rpow_one,div_mul_eq_mul_div]

def allowed (M N : Mat) (ε : ℝ) :=
  Optics.weight (M - N) ≤ radius M ^ (1+ε) * Optics.weight M

theorem recovery (w : Traveller b.o a p C) (v : Visit s b j t C)
    (he : ∀ᶠ i in s.u, event (sampleAt b p (t i))) {ε : ℝ} (hε : 0 < ε)
    (hn : ∀ᶠ i in s.u, allowed (imageAt b a p (t i)) (W i) ε) :
    (∀ᶠ i in s.u, invariant (W i) ≠ 0) ∧
    Read s (fun i => ‖special (W i)-special (imageAt b a p (t i))‖) 0 := by
  obtain ⟨_,hm⟩ := crossing w v he
  obtain ⟨_,_,_,_,hv,h,r⟩ := v.read p
  obtain ⟨_,hp⟩ := w.boost r r.initial
  have hl := v.light p
  let c i := factor (sampleAt b p (t i)) (lapse b.o (t i) (p (t i) 0))
  have hc : ∀ᶠ i in s.u, c i ≠ 0 :=
    (h.valid.and hl).mono fun _ hi => factor_ne hi.1 hi.2
  have ha := mtx h
  have hh : ∀ᶠ i in s.u, imageAt b a p (t i) =
      c i • turn (Particle.velocity b.o a p (t i)) (A (sampleAt b p (t i))) := by
    filter_upwards [h.valid] with i hi
    unfold imageAt Instant.matrix sampleAt Boost.rest
    unfold sampleAt at hi
    rw [physical_eq hi,Matrix.mul_smul,Matrix.smul_mul]
    rfl
  obtain ⟨hs,hf⟩ := stable (N := W) ha hp (regular h hv.sweep ha) hc (extra hm hε)
    ((hn.and hh).mono fun _ hi => by rw [← hi.2]; exact hi.1)
  exact ⟨hs,hf.congr (hh.mono fun i hi => by simp only [hi])⟩

end
end Tidal.Precision
