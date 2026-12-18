import Tidal.Plateau.Guard
import Tidal.Science.Area

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant Spectral
open scoped Classical

variable {A C x : ℝ} {b : Logbook A C x} {i : ℕ} {t : ℝ} {s : Scale ℕ}

namespace Logbook.Zoom
open Tilt Optics Tidal.Precision
variable {f : ℕ → ℝ} {a : Particle.Mark}

theorem masses (r : b.Zoom s) (hf : ∀ i, f i ∈ b.band i)
    (w : Traveller b.a.o a b.particle C) :
    let M := fun i => imageAt b.a a b.particle (f i)
    (∃ x > 0, Read s (fun i => radius (M i)/scaleAt b.a.o (f i)) x) ∧
    ∃ y > 0, Read s (fun i =>
      radius (M i)*‖invariant (M i)‖*b.a.o.R (f i)^4) y := by
  have v := r.visit_at hf
  obtain ⟨X,h,z,n,p,m,l⟩ := v.read b.particle
  change View s (fun _ => b.a) b.j X f (b.θ ∘ f) h z at p
  change Sample s (here b f) n X.H 0 X.P h z at m
  obtain ⟨u,y,d,hx,hm⟩ := fit r hf p m
  obtain ⟨_,hb⟩ := w.boost l l.initial
  obtain ⟨e,he,hw⟩ := w.energy l l.initial
  obtain ⟨hi,_,hI,_⟩ := read_coeff p m
  obtain ⟨k,hk,hk',h₁⟩ := hi.norm
  have hk₀ : 0 < k := hk'.lt_of_ne fun h => (ns_pos.mpr hI).ne' (by rw [← h₁,← h]; ring)
  have hd := ns_pos.mpr (sub_ne_zero.mpr hx.distinct)
  have ht := screen_contrast m hb (v.light b.particle) hm rfl hd hk
  let D := k/(2*ns (u-y))/2
  have hD : 0 < D := by unfold D; positivity
  have hr := half hb.inverse (hb.timelike.mono fun _ h => div_pos one_pos h.1) hD
    (by rw [show 2*D = k/(2*ns (u-y)) by unfold D; ring]; exact ht)
    (M := fun i => imageAt b.a a b.particle (f i))
  constructor
  · have hz := p.from_zone (.of_forall fun i => b.in_zone (hf i))
    obtain ⟨j,hj,hc⟩ := cone_value (o := b.a.o) (t := f) (θ := b.θ ∘ f) hz m.rz
      b.clear (.of_forall fun i => ((b.track.full _).speed _ (b.within_arc (hf i))).1)
    refine ⟨D*(j^2/e^4),by positivity,(hr.mul ((hc.pow 2).div (hw.pow 4) (by positivity))).congr ?_⟩
    filter_upwards [v.starts] with i hi' using
      (scale_id (a := a) (p := b.particle) hi'.active _).symm
  refine ⟨D*k/(2*4*e^4),by positivity,((hr.mul hk).div
    (((Read.two s).mul (Read.four s)).mul (hw.pow 4)) (by positivity)).congr ?_⟩
  filter_upwards [v.starts,hb.timelike] with i hi' hv
  rw [show (2:ℝ)*4 = 8 by norm_num]
  exact (Cost.trace_units (b := b.a) hi'.active hv).symm

end Logbook.Zoom

namespace Tilt
open Cost Tidal.Precision

theorem logarithm {g : ℕ → ℝ} {y : s.K} (hy : 0 < y) (hg : Read s g y) :
    ∀ᶠ i in s.u, 0 < g i ∧ |log (g i)| ≤ s.height i := by
  filter_upwards [hg.positive hy,hg.finite 1 one_pos,hg.ratio hy.ne' 1 one_pos] with i hi ha hb
  rw [abs_of_pos hi,← log_le_iff_le_exp hi,one_mul] at ha
  rw [abs_of_pos hi,← lt_log_iff_exp_lt hi,one_mul] at hb
  exact ⟨hi,abs_le.mpr ⟨hb.le,ha⟩⟩

theorem clearance_log {M : ℕ → Mat} {R : ℕ → ℝ} {y : s.K} (hy : 0 < y)
    (h : Read s (fun i => radius (M i)*‖invariant (M i)‖*R i^4) y) :
    ∀ᶠ i in s.u, 0 < clearance (M i)^2 * R i^4 ∧
      |log (clearance (M i)^2 * R i^4)| ≤ s.height i := by
  obtain ⟨x,hx⟩ := bounded h (f := fun i => clearance (M i)^2 * R i^4)
    (.of_forall fun i => by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (clearance_mass _).1 (by positivity))
  have he : y ≤ 2*x := h.le ((Read.two s).mul hx) (.of_forall fun i => by
    rw [← mul_assoc 2]
    exact mul_le_mul_of_nonneg_right (clearance_mass _).2 (by positivity))
  exact logarithm (pos_of_mul_pos_right (hy.trans_le he) two_pos.le) hx

theorem clocks {M : Mat} {o : Orbit} {H T : ℝ} (ht : o.a ≤ t)
    (ha : |o.T t-T| ≤ 2*H)
    (hd : 0 < radius M/scaleAt o t ∧ |log (radius M/scaleAt o t)| ≤ H)
    (hc : 0 < clearance M^2*o.R t^4 ∧ |log (clearance M^2*o.R t^4)| ≤ H) :
    Resolves M T (log (o.φ t)) (10*H) := by
  have hg := o.rpos ht
  have hp := o.φpos ht
  have hr : 0 < radius M := by
    have h := (lt_div_iff₀ (scale_pos ht)).mp hd.1
    rwa [zero_mul] at h
  have hu := (clearance_nonneg M).lt_of_ne fun h => hc.1.ne (by rw [← h]; ring)
  have hw := hu.trans_le (clearance_le M)
  have he : log (clearance M) = log (radius M)+log (Optics.weight M) := log_mul hr.ne' hw.ne'
  have h₁ := hd.2
  have h₂ := hc.2
  have hh := (abs_nonneg _).trans h₁
  rw [log_div hr.ne' (scale_pos ht).ne',scaleAt,log_mul (by positivity) (by positivity),
    log_pow,log_pow,abs_le] at h₁
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,abs_le] at h₂
  rw [Orbit.T,abs_le] at ha
  push_cast at h₁ h₂
  refine ⟨hu,?_,?_⟩
  · rw [area,abs_le]
    constructor <;> linarith only [ha.1,ha.2,h₂.1,h₂.2,hh]
  rw [twist,abs_le]
  constructor <;> linarith only [he,h₁.1,h₁.2,h₂.1,h₂.2,hh]

end Tilt

namespace Logbook
open Tilt Cost
variable {c : ℝ}

theorem both_times (b : Logbook A C x) (hm : moving b.a.o c (b.θ 0) b.start) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ t ∈ b.band i,
      |b.a.o.T t-b.area i| ≤ K*log (b.area i) ∧
      Resolves (b.tide t) (b.area i) (log (b.a.o.φ t)) (K*log (b.area i)) := by
  let _ : ∀ i, Nonempty (b.band i) := fun i => ⟨⟨_,b.first_in i⟩⟩
  have aux : ∀ s : Scale ℕ, b.Zoom s → ∀ f : ℕ → ℝ, (∀ i, f i ∈ b.band i) →
      ∀ᶠ i in s.u, |b.a.o.T (f i)-b.area i| ≤ 10*s.height i ∧
      Resolves (b.tide (f i)) (b.area i) (log (b.a.o.φ (f i))) (10*s.height i) := by
    intro s r f hf
    have w := represent b.track.tail b.geodesic hm
    obtain ⟨⟨_,hx,h⟩,_,hy,g⟩ := r.masses hf w
    filter_upwards [logarithm hx h,clearance_log hy g,r.close_time hf,r.area_close,
      s.top.eventually (eventually_gt_atTop 0)] with i hd hc ht ha hp
    have he : |b.a.o.T (f i)-b.area i| ≤ 2*s.height i := by
      rw [abs_le] at ht ha ⊢
      constructor <;> linarith only [ht.1,ht.2,ha.1,ha.2]
    refine ⟨by linarith only [he,hp],?_⟩
    rw [tide,← image_eq b.geodesic c (b.dated (hf i))]
    exact Tilt.clocks (active (b.within_arc (hf i))) he hd hc
  obtain ⟨K,hk,h⟩ := b.uniform (P := fun i => b.band i) (R := fun i t k =>
    |b.a.o.T t-b.area i| ≤ k ∧ Resolves (b.tide t) (b.area i) (log (b.a.o.φ t)) k)
    (fun _ _ _ _ h hi => ⟨hi.1.trans h,hi.2.valid,hi.2.clock.trans h,hi.2.field.trans h⟩)
    (fun s r p => aux s r (fun i => (p i).1) (fun i => (p i).2))
  exact ⟨K,hk,h.mono fun _ hi _ ht => hi ⟨_,ht⟩⟩

end Logbook

namespace Actual
variable {g : Weaver.Metric} (p : Actual g b) {c : ℝ}
include p

theorem band_area (hm : moving b.a.o c (b.θ 0) b.start) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ (f : Axes b) τ, τ ∈ Icc (b.lead i) (b.beat i) →
      let t := b.parameter τ
      |b.a.o.T t-b.area i| ≤ K*log (b.area i) ∧
      Cost.Resolves (f.weyl g τ) (b.area i) (log (b.a.o.φ t)) (K*log (b.area i)) := by
  obtain ⟨K,hk,h⟩ := b.both_times hm
  refine ⟨K,hk,?_⟩
  filter_upwards [h] with i hi f τ ht
  have hh := (b.between ht).1
  have h₀ := b.dated hh
  obtain ⟨ha,hb⟩ := hi _ hh
  have hu := Gauge.rotation (f.ortho _ h₀) (b.geodesic.unit _ h₀) (f.time _ h₀)
  have hw : Optics.weight (f.weyl g τ) = Optics.weight (b.tide (b.parameter τ)) := by
    rw [Axes.weyl,Axes.matrix,Gauge.rest_change _ _ (f.ortho _ h₀) (b.geodesic.unit _ h₀),
      Optics.weight,Gauge.unmapped,Gauge.power_eq hu,p.measurement _ h₀]
    rfl
  have hd : Cost.clearance (f.weyl g τ) = Cost.clearance (b.tide (b.parameter τ)) := by
    rw [Cost.clearance,hw,Axes.weyl,← f.at_age g h₀,(p.read_noise f h₀).exactRadius]
    rfl
  refine ⟨ha,hd.symm ▸ hb.valid,?_,?_⟩
  · rw [Cost.area,hd]
    exact hb.clock
  rw [Cost.twist,hd,hw]
  exact hb.field

end Actual

end
end Tidal.Letter
