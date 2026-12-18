import Tidal.Pulse.Test

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

def one (r : Polar) := 27/2 < (S r).re

def Before (x : Core ℝ) (r : Polar) (v : ℝ) : Prop :=
  passage r ∧ 0 < slope r v ∧ x.y r.h ∈ Ioo 0 x.mid

def After (x : Core ℝ) (r : Polar) (v : ℝ) : Prop :=
  finish r ∧ slope r v < 0 ∧ 1/2 < x.r ∧ x.y r.h ∈ Ioo x.mid x.stop ∧
    (one r ↔ Flux.cutLevel < x.r)

def zone (x : Core ℝ) (r : Polar) : Prop :=
  0 ≤ x.y r.h ∧ (x.y r.h ≤ x.mid ∨ 1/2 < x.r ∧ x.y r.h ≤ x.stop)

def check (x : Core ℝ) (r : Polar) (v : ℝ) : Prop :=
  quad (data r) ≠ 0 ∧
  (event r ∨ zone x r ∧ signal r = 0 → Before x r v ∨ After x r v) ∧
  (x.y r.h = 0 → signal r < 0 ∧ 0 < rateY x r v) ∧
  (x.y r.h = x.mid → 0 < signal r ∧ 0 < rateY x r v) ∧
  (1/2 < x.r → x.y r.h = x.stop → signal r < 0 ∧ 0 < rateY x r v)

theorem level_gap {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {u : R} (h : 1 < u) (he : u ≠ 2) : 27/2 ≠ Pencil.era u := by
  have hp : 0 < 2*u^2-2*u+1 := by nlinarith [sq_nonneg (2*u-1)]
  have hh := sub_pos.mpr h
  intro ht
  rw [Pencil.era,eq_div_iff (by positivity)] at ht
  apply mul_ne_zero (sub_ne_zero.mpr he) hp.ne'
  linarith only [ht]

variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ} {C : ℝ}
variable {t θ v : ι → ℝ} {x : Core s.K} {h z : s.K}

namespace View
variable (p : View s a j x t θ h z)
include p

theorem from_zone (he : ∀ᶠ i in s.u, zone (origin (a i) (j i)) (atPoint a t θ i)) : z ≠ 0 := by
  have hy := p.read_y p.re
  refine p.inland p.unit (hy.nonneg (he.mono fun _ hi => hi.1)) ?_
  rcases Ultrafilter.eventually_or.mp (he.mono fun _ hi => hi.2) with hr|hr
  · exact (hy.le p.read_mid hr).trans_lt p.split.2.2.1
  obtain ⟨_,hi,hl⟩ := (hr.and p.live).exists
  exact (hy.le p.read_stop (hr.mono fun _ hi => hi.2)).trans_lt (p.plus (hl.mp hi.1)).2

theorem detect (hv : ∀ᶠ i in s.u, |v i| ≤ 1)
    (he : ∀ᶠ i in s.u, Tides.event (atPoint a t θ i) ∨
      zone (origin (a i) (j i)) (atPoint a t θ i) ∧ signal (atPoint a t θ i) = 0) :
    ∀ᶠ i in s.u, Before (origin (a i) (j i)) (atPoint a t θ i) (v i) ∨
      After (origin (a i) (j i)) (atPoint a t θ i) (v i) := by
  have h0 : z ≠ 0 ∧ ∀ᶠ i in s.u, (S (atPoint a t θ i)).im = 0 := by
    rcases Ultrafilter.eventually_or.mp he with he|he
    · exact ⟨p.nonzero he,he.mono fun _ hi => hi.elim And.left And.left⟩
    have hz := p.from_zone (he.mono fun _ hi => hi.1)
    exact ⟨hz,p.imag hz (he.mono fun _ hi => hi.2)⟩
  have hy := p.read_y p.re
  rcases p.event hv h0.1 h0.2 with ⟨h1,_,hr⟩|⟨h1,ht,hs,hr⟩
  · rw [h1] at hy
    filter_upwards [hr,hy.positive p.split.1,hy.lt p.read_mid p.split.2.1] with i hh hl hu
    exact .inl ⟨hh.1,hh.2,hl,hu⟩
  rw [h1] at hy
  have ho := one_lt_pow₀ p.sweep.ordered (by decide : 2 ≠ 0)
  have hb := Pulse.compare (Read.ofNat s 27).half hs (level_gap ho p.level)
  filter_upwards [hr,p.read_mid.lt hy p.split.2.2.2,hy.lt p.read_stop (p.plus ht).1,
    p.live,p.high,hb] with i hh hl hu hi hq hk
  exact .inr ⟨hh.1,hh.2,hi.mpr ht,⟨hl,hu⟩,hk.trans ((Pencil.bit ho).trans hq.symm)⟩
end View

theorem View.verified (p : View s a j x t θ h z) (hv : ∀ᶠ i in s.u, |v i| ≤ 1) :
    ∀ᶠ i in s.u, check (origin (a i) (j i)) (atPoint a t θ i) (v i) := by
  obtain ⟨hl,h1,h2,h3⟩ := p.split
  have hm := hl.trans h1
  have hy := p.read_y p.re
  refine p.regular.and ((Ultrafilter.eventually_imp.mpr (p.detect hv)).and
    ((Ultrafilter.eventually_imp.mpr ?_).and
      ((Ultrafilter.eventually_imp.mpr ?_).and (Ultrafilter.eventually_imp.mpr
        fun hi => Ultrafilter.eventually_imp.mpr ?_))))
  · intro he
    have hh := hy.eq (Read.zero s) he
    have hz := p.inland p.unit hh.ge (hh.trans_lt p.sweep.radius)
    obtain ⟨c,hc,hs⟩ := p.read_signal hz
    rw [hh] at hs
    exact (hs.lt (Read.zero s) (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hc (sub_neg.mpr hl)) (sub_pos.mpr (hm.trans h3)))).and
        (p.positive_speed hv hz)
  · intro he
    have hh := hy.eq p.read_mid he
    have hz := p.inland p.unit (hm.trans_eq hh.symm).le (hh.trans_lt h2)
    obtain ⟨c,hc,hs⟩ := p.read_signal hz
    rw [hh] at hs
    exact (hs.positive (mul_pos (mul_pos hc (sub_pos.mpr h1)) (sub_pos.mpr h3))).and (p.positive_speed hv hz)
  · intro he
    obtain ⟨_,hc,ht⟩ := (hi.and p.live).exists
    obtain ⟨h4,h5⟩ := p.plus (ht.mp hc)
    have hh := hy.eq p.read_stop he
    have hz := p.inland p.unit ((hm.trans (h3.trans h4)).trans_eq hh.symm).le (hh.trans_lt h5)
    obtain ⟨c,hc,hs⟩ := p.read_signal hz
    rw [hh] at hs
    exact (hs.lt (Read.zero s) (mul_neg_of_pos_of_neg
      (mul_pos hc (sub_pos.mpr (h1.trans (h3.trans h4)))) (sub_neg.mpr h4))).and
        (p.positive_speed hv hz)

end
end Tidal.Pulse
