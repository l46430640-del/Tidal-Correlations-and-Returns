import Tidal.Dial.Orientation
import Tidal.Dial.Quiet
import Tidal.Dial.Gaps
import Tidal.Window.Duration

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical

variable {A C x : ℝ} {b : Logbook A C x} {s : Scale ℕ} {c D : ℝ}
  {N : ℕ → Mat} {t : ℕ → ℝ}

/-- A common test for the geometric and the instrument error scales. -/
def sufficient (M N : Mat) (T H : ℝ) :=
  Optics.weight (M-N) ≤ exp (2*T-H) ∨
  Optics.weight (M-N) ≤ exp (-H)*Cost.clearance M

theorem sufficient.mono {M N : Mat} {T H K : ℝ} (h : sufficient M N T K)
    (hl : H ≤ K) : sufficient M N T H :=
  h.imp (fun hi => hi.trans (exp_le_exp.mpr (sub_le_sub_left hl _)))
    fun hi => hi.trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (neg_le_neg hl)) (Cost.clearance_nonneg _))

namespace Logbook.Zoom
variable (r : b.Zoom s)
include r

theorem amount (hf : ∀ i, t i ∈ b.band i)
    (hn : ∀ᶠ i in s.u, Optics.weight (b.tide (t i)-N i) ≤ exp (2*b.area i-8*s.height i)) :
    Read s (fun i => Dial.loss b.a.o b.θ b.v (t i) (N i)) 0 := by
  refine small_iff.mpr ⟨1,one_pos,?_⟩
  filter_upwards [hn,r.close_time hf,r.area_close,s.top.eventually (eventually_gt_atTop 0)]
    with i hi ht ha hp
  have hx := b.a.o.rpos (active (b.within_arc (hf i)))
  rw [Dial.loss,abs_of_nonneg (mul_nonneg (sq_nonneg _) (show 0 ≤ Optics.weight _ from sqrt_nonneg _))]
  change b.a.o.R (t i)^2*Optics.weight (b.tide (t i)-N i) ≤ _
  apply (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans
  have hh : (b.a.o.R (t i))^2 = exp (-2*b.a.o.T (t i)) := by
    rw [Orbit.T,neg_mul_neg,two_mul,exp_add,exp_log hx,sq]
  rw [hh,← exp_add,exp_le_exp]
  linarith only [hp,(abs_le.mp ht).1,(abs_le.mp ha).2]

theorem accuracy {u : ℕ → ℝ} (hD : 0 < D) (hu : Read s u 0) :
    ∀ᶠ i in s.u, |u i| ≤ exp (-(D*log (b.area i))) := by
  obtain ⟨k,hk,he⟩ := small_iff.mp hu
  filter_upwards [he,r.overhead (div_pos hD hk)] with i hi hh
  rw [div_mul_eq_mul_div,div_le_iff₀ hk] at hh
  exact hi.trans (exp_le_exp.mpr (neg_le_neg (by rw [mul_comm k]; exact hh)))

theorem calibration (hf : ∀ i, t i ∈ b.band i)
    (hn : ∀ᶠ i in s.u, sufficient (b.tide (t i)) (N i) (b.area i) (10*s.height i)) :
    (∀ᶠ i in s.u, Optics.weight (b.tide (t i)-N i) ≤ exp (2*b.area i-8*s.height i)) ∨
    (¬ moving b.a.o c (b.θ 0) b.start ∧ Dial.QuietNoise s b.a.o b.θ b.v t N) := by
  rcases s.u.em (fun i => Optics.weight (b.tide (t i)-N i) ≤ exp (2*b.area i-8*s.height i))
    with h|h
  · exact .inl h
  have he : ∀ᶠ i in s.u, Optics.weight (b.tide (t i)-N i) ≤
      exp (-(10*s.height i))*Cost.clearance (b.tide (t i)) := by
    filter_upwards [hn,h,s.top.eventually (eventually_gt_atTop 0)] with i hi hh hp
    exact hi.resolve_left fun h' => hh (h'.trans (exp_le_exp.mpr (by linarith only [hp])))
  right
  constructor
  · intro hm
    obtain ⟨K,hK,hk⟩ := b.both_times hm
    obtain ⟨i,hi,hu,h₀,hh⟩ := (he.and ((hk.filter_mono r.sub).and
      ((r.overhead hK).and h))).exists
    have hd := (hu _ (hf i)).2
    have ht := (abs_le.mp hd.clock).2
    unfold Cost.area at ht
    apply hh
    refine hi.trans ?_
    rw [← exp_log hd.valid,← exp_add,exp_le_exp]
    linarith only [h₀,ht]
  filter_upwards [he,s.top.eventually (eventually_gt_atTop 0)] with i hi hp
  exact hi.trans (mul_le_mul (exp_le_exp.mpr (by linarith only [hp]))
    (Cost.clearance_le _) (Cost.clearance_nonneg _) (exp_pos _).le)

theorem estimate (c : ℝ) (hf : ∀ i, t i ∈ b.band i)
    (hn : ∀ᶠ i in s.u, sufficient (b.tide (t i)) (N i) (b.area i) (10*s.height i)) :
    (∀ᶠ i in s.u, Span.Indicates (Dial.q (N i)) (b.compression i)) ∧
    Read s (fun i => Dial.time (N i)/(b.endTime-b.age (t i))-1) 0 ∧
    Read s (fun i => Dial.time (N i)/(b.beat (i+1)-b.age (t i))-1) 0 ∧
    ∀ᶠ i in s.u, Dial.fast (N i) ↔ moving b.a.o c (b.θ 0) b.start := by
  have hN := r.calibration (c := c) hf hn
  have v := r.visit_at hf
  obtain ⟨X,h,z,n,p,m,l⟩ := v.read b.particle
  have hz := p.from_zone (.of_forall fun i => b.in_zone (hf i))
  obtain ⟨_,hl,hr,_⟩ := Tilt.angles r hf p m
  have hd : Rest.Depth s b.θ t b.d :=
    ⟨b.clear,.of_forall fun i => ((b.track.full _).speed _ (b.within_arc (hf i))).1⟩
  have hu : ∀ᶠ i in s.u, crest b.a (b.j i) ≤ b.next i :=
    .of_forall fun i => crest_le (b.chain.increasing (Nat.lt_succ_self i)) (b.record.bit (i+1)).1
  by_cases hm : moving b.a.o c (b.θ 0) b.start
  · have ha : Read s (fun i =>
        Dial.error b.a (momentum b.a.o c b.θ b.v) b.particle (t i) (N i)) 0 := by
      refine (r.amount hf (hN.resolve_right fun h => h.1 hm)).congr ?_
      filter_upwards with i
      have hh : imageAt b.a (momentum b.a.o c b.θ b.v) b.particle (t i) = b.tide (t i) :=
        image_eq b.geodesic c (b.dated (hf i))
      rw [Dial.error,hh]
      rfl
    obtain ⟨hq,h₁,h₂,h₃⟩ := Dial.predict (represent b.track.tail b.geodesic hm) v p m l hz
      hl hr hd.1 hd.2 hu ha
    refine ⟨r.indicates p.toAnchor hq,?_,?_,h₃.mono fun _ h' => iff_of_true h' hm⟩
    · change Read s (fun i => Dial.clock (N i)/
        Duration.left b.a.o b.θ (replica b.a.o c b.θ b.v) (t i)-1) 0 at h₁
      refine h₁.congr ?_
      filter_upwards [h₃] with i h'
      simp only [Dial.time,if_pos h',Duration.left,Duration.stop,exact_replica b.geodesic c,
        endTime,age]
    change Read s (fun i => Dial.clock (N i)/
      (Particle.proper b.a.o b.θ (replica b.a.o c b.θ b.v) (b.w.bit (i+1))-
        Particle.proper b.a.o b.θ (replica b.a.o c b.θ b.v) (t i))-1) 0 at h₂
    refine h₂.congr ?_
    filter_upwards [h₃] with i h'
    simp only [Dial.time,if_pos h',exact_replica b.geodesic c,beat,Function.comp_apply,age]
  have he := p.decision.mpr (((Read.one s).half.le p.r
    (.of_forall fun i => (b.chain.right i).le)).lt_of_ne p.branch.symm)
  obtain ⟨hL,hR⟩ := r.ends p.toAnchor
  have hy := p.read_y p.re
  have hs := b.gauge_increasing.filter_mono r.sub
  have hy₀ := hL.le hy (hs.mono fun i hi => hi.monotoneOn (b.first_in i) (hf i) (hf i).1)
  have hy₁ := hy.le hR (hs.mono fun i hi => hi.monotoneOn (hf i) (b.last_in i) (hf i).2)
  obtain ⟨hq,h₁,h₂,h₃⟩ := Dial.quiet b.track.tail (Rest.exceptional b.track.tail b.geodesic hm)
    v p m l hz hl hr (p.sweep.centers.1.trans_le hy₀) (hy₁.trans_lt (p.sweep.end_era he)) hd hu
      (hN.imp (r.amount hf) And.right)
  exact ⟨r.indicates p.toAnchor hq,h₁,h₂,h₃.mono fun _ h' => iff_of_false h' hm⟩

end Logbook.Zoom

variable {A C x : ℝ} {b : Logbook A C x} {c D : ℝ} {g : Weaver.Metric}

/-- Delay to the next bit after this window, and all time left.
Only observables of the reported matrix enter the estimates. -/
def Logbook.Timed (b : Logbook A C x) (i : ℕ) (τ D : ℝ) (M : Mat) :=
  Span.Indicates (Dial.q M) (b.compression i) ∧
  |Dial.time M/(b.endTime-τ)-1| ≤ exp (-(D*log (b.area i))) ∧
  |Dial.time M/(b.beat (i+1)-τ)-1| ≤ exp (-(D*log (b.area i)))

theorem Logbook.sample_time (b : Logbook A C x) (c : ℝ) (hD : 0 < D) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ t ∈ b.band i, ∀ N : Mat,
      sufficient (b.tide t) N (b.area i) (K*log (b.area i)) →
        b.Timed i (b.age t) D N ∧ (Dial.fast N ↔ moving b.a.o c (b.θ 0) b.start) := by
  let P i := b.band i × Mat
  let _ : ∀ i, Nonempty (P i) := fun i => ⟨⟨⟨_,b.first_in i⟩,0⟩⟩
  let R (i : ℕ) (p : P i) (k : ℝ) :=
    sufficient (b.tide p.1) p.2 (b.area i) k → b.Timed i (b.age p.1) D p.2 ∧
      (Dial.fast p.2 ↔ moving b.a.o c (b.θ 0) b.start)
  have h : ∀ s, b.Zoom s → ∀ p : ∀ i, P i, ∀ᶠ i in s.u, R i (p i) (10*s.height i) := by
    intro s r p
    rcases s.u.em (fun i => sufficient (b.tide (p i).1) (p i).2 (b.area i) (10*s.height i)) with hn|hn
    · obtain ⟨hq,h₁,h₂,h₃⟩ := r.estimate c (t := fun i => (p i).1) (N := fun i => (p i).2)
        (fun i => (p i).1.2) hn
      filter_upwards [hq,r.accuracy hD h₁,r.accuracy hD h₂,h₃] with i hi ha he h'
      exact fun _ => ⟨⟨hi,ha,he⟩,h'⟩
    exact hn.mono fun i hi h' => (hi h').elim
  obtain ⟨K,hk,he⟩ := b.uniform (P := P) (R := R) (fun _ _ _ _ ht hh hv =>
    hh (hv.mono ht)) h
  exact ⟨K,hk,he.mono fun i hi t ht N => hi ⟨⟨t,ht⟩,N⟩⟩

namespace Actual
variable (p : Actual g b)
include p

/-- Arbitrary triad, arbitrary sampling time in the closed interval,
and arbitrary additive errors up to exp(2 T) with a polynomial loss. -/
theorem relative_clock (c : ℝ) (hD : 0 < D) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ (f : Axes b) τ, τ ∈ Icc (b.lead i) (b.beat i) →
      ∀ N : Mat, sufficient (f.weyl g τ) N (b.area i) (K*log (b.area i)) →
        b.Timed i τ D N ∧ (Dial.fast N ↔ moving b.a.o c (b.θ 0) b.start) := by
  obtain ⟨K,hk,h⟩ := b.sample_time c hD
  refine ⟨K,hk,?_⟩
  filter_upwards [h] with i hi f τ ht N hn
  obtain ⟨hf,he⟩ := b.between ht
  have h₀ := b.dated hf
  have ho := f.ortho _ h₀
  have hv := b.geodesic.unit _ h₀
  obtain ⟨U,hu,hq,hc,hm⟩ := Dial.back (e := f.e (b.parameter τ)) (Gauge.rotation ho hv (f.time _ h₀))
    (b.tide (b.parameter τ)) N
  have hd : Cost.clearance (f.weyl g τ) = Cost.clearance (b.tide (b.parameter τ)) := by
    have hw : Optics.weight (f.weyl g τ) = Optics.weight (b.tide (b.parameter τ)) := by
      rw [Axes.weyl,Axes.matrix,Gauge.rest_change _ _ ho hv,Optics.weight,Gauge.unmapped,
        Gauge.power_eq (Gauge.rotation ho hv (f.time _ h₀)),p.measurement _ h₀]
      rfl
    rw [Cost.clearance,hw,Axes.weyl,← f.at_age g h₀,(p.read_noise f h₀).exactRadius]
    rfl
  rw [sufficient,hd,Axes.weyl,Axes.matrix,Gauge.rest_change _ _ ho hv,p.measurement _ h₀] at hn
  have hh := hi _ hf U (by rw [sufficient,hu]; exact hn)
  rw [Logbook.Timed,hq,hc,hm,← he]
  exact hh

theorem sample_clock (c : ℝ) (hD : 0 < D) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ (f : Axes b) τ, τ ∈ Icc (b.lead i) (b.beat i) →
      ∀ N : Mat, Optics.weight (f.weyl g τ-N) ≤ exp (2*b.area i-K*log (b.area i)) →
        b.Timed i τ D N ∧ (Dial.fast N ↔ moving b.a.o c (b.θ 0) b.start) := by
  obtain ⟨K,hk,h⟩ := p.relative_clock c hD
  exact ⟨K,hk,h.mono fun _ hi f t ht N hn => hi f t ht N (.inl hn)⟩

end Actual

end
end Tidal.Letter
