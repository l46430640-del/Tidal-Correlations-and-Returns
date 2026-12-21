import Tidal.Replica.Proper

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}
open Passage Shadow
variable {z : Train} {i : ℕ}

namespace Normal
variable (h : Normal s r x)
include h

theorem record (hr : z.o = r.o) (ha : sin (r.angle x) ≠ 0) :
    let f := fun i => Zoom.pivot z i (r.angle x)
    Tendsto (r.clock ∘ f) atTop atTop ∧
      (∀ᶠ i in atTop, crest s (r.clock (f i)) x ∧
        s.theta (r.site (f i) x)*left s x (r.clock (f i)) ∈ Icc (2/3:ℝ) (8/3)) ∧
      (fun i => Optics.balance (s.physical (r.site (f i) x))) =ᶠ[atTop] readingAt z (r.angle x) := by
  have ht := escapes z ha
  refine ⟨r.late.comp ht,?_,?_⟩
  · filter_upwards [peaks z ha,ht.eventually (h.nondegenerate hr),ht.eventually h.peak_time]
      with i hi hm hb
    have hv := hi.tilt_zero
    rw [hr] at hv
    exact ⟨hm _ hi,hb hv⟩
  filter_upwards [ht.eventually h] with i hi
  rw [hi.normal_ratio,readingAt,hr]

theorem strength (ha : sin (r.angle x) ≠ 0) :
    ∃ f : ℕ → ℝ, Tendsto f atTop atTop ∧
      (∀ᶠ m in atTop, crest s (f m) x ∧
        s.theta (f m,x)*left s x (f m) ∈ Icc (2/3:ℝ) (8/3)) ∧
      Tendsto (fun m => pseudoscalar s (f m,x)) atTop atTop ∧
      ∃ b ≥ 6/(5*√5), Tendsto (fun m => normalized s (f m,x)) atTop (𝓝 b) := by
  obtain ⟨z,hr⟩ := arrangement r.o
  obtain ⟨q,hq,j,hj,_,hc⟩ := recurrent z
  obtain ⟨ht,hn,hu,_⟩ := hc (r.angle x) ha
  obtain ⟨hv,he,_⟩ := h.record hr ha
  refine ⟨_,hv.comp hj,hj.eventually he,?_,_,bound hq,?_⟩
  · refine (hu.const_mul_atTop (pow_pos (r.positive s) 4)).congr' ?_
    filter_upwards [ht.eventually h] with m hm
    simp only [Function.comp_apply]
    rw [hr]
    exact hm.pseudoscalar.symm
  refine hn.congr' ?_
  filter_upwards [ht.eventually h,hj.eventually (peaks z ha)] with m hm hp
  have hh := hp.tilt_zero
  rw [hr] at hh
  rw [hr]
  exact (hm.normalized hh).symm

theorem blowup (ha : sin (r.angle x) ≠ 0) (K : ℝ)
    {c : ℝ} (hc : c < 32/(135*√5)) :
    ∃ᶠ T in atTop, crest s T x ∧ K < pseudoscalar s (T,x) ∧
      c < left s x T^4*pseudoscalar s (T,x) := by
  obtain ⟨f,hf,he,hp,b,hb,hn⟩ := h.strength ha
  have hh : c < (2/3:ℝ)^4*b := hc.trans_le (le_trans (by field_simp; norm_num :
    32/(135*√5) ≤ (2/3:ℝ)^4*(6/(5*√5))) (mul_le_mul_of_nonneg_left hb (by positivity)))
  intro hno
  obtain ⟨m,⟨hm,hv⟩,hk,hd,hn⟩ := (he.and ((hp.eventually (eventually_gt_atTop K)).and
    (((hn.const_mul ((2/3:ℝ)^4)).eventually (lt_mem_nhds hh)).and (hf.eventually hno)))).exists
  apply hn
  refine ⟨hm,hk,lt_of_lt_of_le hd ?_⟩
  let p : Point := (f m,x)
  have ht := s.positive_expansion p
  have hz : 0 ≤ normalized s p := div_nonneg (abs_nonneg _) (pow_pos ht _).le
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/3) hv.1 4) hz).trans_eq ?_
  change (s.theta p*left s x (f m))^4*normalized s p = left s x (f m)^4*pseudoscalar s p
  unfold normalized
  field_simp

end Normal

def peakRatio (s : Model) (r : Reference) (x : ℝ) (z : Train) (i : ℕ) :=
  Optics.balance (s.physical (r.site (Zoom.pivot z i (r.angle x)) x))

theorem Normal.gap (h : Normal s r x) (hr : z.o = r.o) (ha : sin (r.angle x) ≠ 0) :
    Tendsto (peakRatio s r x z) atTop (𝓝 (4/3)) ∨
      ∃ R ≤ 7/6, ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
        Tendsto (peakRatio s r x z ∘ j) atTop (𝓝 R) := by
  have he : peakRatio s r x z =ᶠ[atTop] readingAt z (r.angle x) := (h.record hr ha).2.2
  rcases read_gap z ha with hg|⟨R,hR,j,hj,hg⟩
  · exact Or.inl (hg.congr' he.symm)
  exact .inr ⟨R,hR,j,hj,hg.congr' (he.symm.comp_tendsto hj)⟩

theorem Normal.calibration (h : Normal s r x) (hr : z.o = r.o) (ha : sin (r.angle x) ≠ 0) :
    ∀ᶠ i in atTop,
      let p := r.site (Zoom.pivot z i (r.angle x)) x
      1 < peakRatio s r x z i ∧
      |peakRatio s r x z i-magnetic (Q z i)| ≤ 28*err z i*ratio z i^2 ∧
      ∀ e, Gauge.Ortho e →
        |quotient (Matrix.trace (s.rest p e ^ 2))-scalar (Q z i)| ≤ 20*err z i*ratio z i := by
  filter_upwards [peaks z ha,(escapes z ha).eventually h,(h.record hr ha).2.2] with i hi hc hg
  have hv := hi.middle
  rw [hr] at hv
  refine ⟨(hc.peak_ratio ha hv).1,?_,?_⟩
  · rw [peakRatio,hg]
    exact hi.normal
  intro e he
  have hs : quotient (Matrix.trace (s.rest (r.site (Zoom.pivot z i (r.angle x)) x) e ^ 2)) =
      quotient (s.scalar (r.site (Zoom.pivot z i (r.angle x)) x)) := by
    rw [quotient,s.imaginary _ he,s.trace_power _ he,(Gauge.coordinates he _).1]
    rfl
  rw [hs,hc.quotient,← hr]
  exact hi.invariant

end
end Tidal.Replica
