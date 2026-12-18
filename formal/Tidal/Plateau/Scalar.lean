import Tidal.Advance.Depth
import Tidal.Plateau.Uniform

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant Spectral
open scoped Classical

variable {A C x : ℝ} {b : Logbook A C x} {i : ℕ} {t : ℝ} {s : Scale ℕ}

namespace Tilt

theorem parity (e : Frame.Axis → Boost.Four) (σ : ℂ) :
    spread (Gauge.parity e σ) = spread σ := by
  let a := Gauge.parity e
  have hp (d z : ℂ) (h : Root d d z) : Root (a d) (a d) (a z) := by
    simpa only [Root,map_pow,map_sub,map_mul,map_zero] using congrArg a (show z^3-d*z-d = 0 from h)
  have hr (d : ℂ) : radii (Root (a d) (a d)) = radii (Root d d) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hi := hp _ _ hz
      rw [show a (a d) = d from Gauge.equiv e _] at hi
      exact ⟨_,hi,Gauge.norm e z⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨_,hp _ _ hz,Gauge.norm e z⟩
  have ha : a (27/(4*σ)) = 27/(4*Gauge.parity e σ) := by
    rw [map_div₀,map_mul,map_ofNat,map_ofNat]
  simp only [spread,spanOf,← ha,hr]

end Tilt

namespace Logbook
variable (b : Logbook A C x)

theorem dated (ht : t ∈ b.band i) : 0 ≤ t :=
  b.geodesic.zero.ge.trans (active (b.within_arc ht))

theorem between (ht : t ∈ Icc (b.lead i) (b.beat i)) :
    b.parameter t ∈ b.band i ∧ b.age (b.parameter t) = t := by
  have hl : t ∈ b.life := ⟨(b.lead_in i).1.trans ht.1,ht.2.trans_lt (b.beat_in i).2⟩
  obtain ⟨hn,he⟩ := b.time hl
  exact ⟨⟨(b.geodesic.strict.le_iff_le (b.dated (b.first_in i)) hn).mp (ht.1.trans_eq he.symm),
    (b.geodesic.strict.le_iff_le hn (b.dated (b.last_in i))).mp (he.trans_le ht.2)⟩,he⟩

end Logbook

namespace Actual
open BianchiIX Tilt
variable {g : Weaver.Metric} (p : Actual g b)
include p

theorem raw (f : Axes b) (ht : 0 ≤ t) :
    f.signal g (b.age t) = Gauge.parity (f.e t) (S (body b.a b.θ t)) := by
  rw [Axes.signal,f.at_age _ ht,Axes.matrix,(Gauge.observer _ _ (f.ortho t ht)
    (b.geodesic.unit t ht)).1,← p.sample ht]
  rfl

/-- Any instant between the two crossings works, including both endpoints.
The same bound applies to both orientations and all triads. -/
theorem plateau {D : ℝ} (hD : 0 < D) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ (f : Axes b) τ, τ ∈ Icc (b.lead i) (b.beat i) →
      spread (f.signal g τ) = Spectral.ratio (f.weyl g τ) ∧
      ∀ σ, ‖σ-f.signal g τ‖ ≤ b.sharp i D →
        σ ≠ 0 ∧ |spread σ-1-gaussMap^[i] x| ≤ b.sharp i K := by
  obtain ⟨K,hK,hh⟩ := b.flashes hD
  refine ⟨K,hK,?_⟩
  filter_upwards [hh] with i hi f τ ht
  obtain ⟨hm,hτ⟩ := b.between ht
  let u := b.parameter τ
  have hu : 0 ≤ u := b.dated hm
  have he : f.signal g τ = Gauge.parity (f.e u) (S (body b.a b.θ u)) :=
    hτ ▸ p.raw f hu
  constructor
  · have hn := (hi ⟨u,_,hm,by rw [sub_self,norm_zero]; exact (exp_pos _).le⟩).2.1
    rw [he,parity,Axes.weyl,(p.axes f hu).2.2.1]
    exact exact_ratio (Frame.pose_valid (active (b.within_arc hm)) _)
      (Frame.lapse_pos (active (b.within_arc hm)) _) (b.geodesic.unit u hu) hn
  intro σ hs
  have hn : ‖Gauge.parity (f.e u) σ-S (body b.a b.θ u)‖ ≤ b.sharp i D := by
    rw [← Gauge.norm (f.e u),map_sub,Gauge.equiv,← he]
    exact hs
  obtain ⟨ha,_,hd⟩ := hi ⟨_,_,hm,hn⟩
  change |spread (Gauge.parity (f.e u) σ)-1-gaussMap^[i] x| ≤ _ at hd
  rw [parity] at hd
  exact ⟨fun h => ha (by change Gauge.parity _ σ = 0; rw [h,map_zero]),hd⟩

end Actual

namespace Logbook
open BianchiIX
variable {M η y : ℕ → ℝ}

theorem Within.dominate (h : b.Within M) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ i in atTop, b.sharp i K ≤ exp (-M i)/2 := by
  have hl := log_pos (show (1:ℝ)<2 by norm_num)
  filter_upwards [h (K+log 2) (by positivity),
    (tendsto_log_atTop.comp b.area_top).eventually (eventually_ge_atTop 1)] with i hi hh
  rw [sharp,show exp (-M i)/2 = exp (-M i-log 2) by
    rw [exp_sub,exp_log (by norm_num : (0:ℝ)<2)],exp_le_exp]
  change 1 ≤ log (b.area i) at hh
  linarith only [hi,mul_le_mul_of_nonneg_left hh hl.le]

theorem sharp_ahead (hx : Watch.Typical x) (hm : Watch.Precision M) (h : b.Within M)
    {K : ℝ} (hK : 0 < K)
    (hy : ∀ᶠ i in atTop, |y i-gaussMap^[i] x| ≤ b.sharp i K)
    (hη : ∀ᶠ i in atTop, |η i-y i| ≤ exp (-M i)) : b.Ahead η M := by
  apply b.of_accurate hx hm
  filter_upwards [hy,hη,h.dominate hK] with i hi he hd
  exact (abs_sub_le _ _ _).trans ((add_le_add he (hi.trans hd)).trans (by linarith))

end Logbook

namespace Actual
open Tilt
variable {g : Weaver.Metric} {M τ η : ℕ → ℝ} (p : Actual g b)
include p

theorem during (f : Axes b) (hx : Watch.Typical x) (hm : Watch.Precision M)
    (h : b.Within M) (ht : ∀ᶠ i in atTop, τ i ∈ Icc (b.lead i) (b.beat i))
    (hη : ∀ᶠ i in atTop, |η i-(Spectral.ratio (f.weyl g (τ i))-1)| ≤ exp (-M i)) :
    b.Ahead η M := by
  obtain ⟨K,hK,he⟩ := p.plateau one_pos
  refine Logbook.sharp_ahead hx hm h hK ?_ hη
  filter_upwards [ht,he] with i hi ha
  obtain ⟨hd,hn⟩ := ha f _ hi
  rw [← hd]
  exact (hn _ (by rw [sub_self,norm_zero]; exact (exp_pos _).le)).2

theorem complex_sample (f : Axes b) (hx : Watch.Typical x) (hm : Watch.Precision M)
    (h : b.Within M) (ht : ∀ᶠ i in atTop, τ i ∈ Icc (b.lead i) (b.beat i))
    {D : ℝ} (hD : 0 < D) {σ : ℕ → ℂ}
    (hs : ∀ᶠ i in atTop, ‖σ i-f.signal g (τ i)‖ ≤ b.sharp i D) :
    b.Ahead (fun i => spread (σ i)-1) M := by
  obtain ⟨K,hK,he⟩ := p.plateau hD
  refine Logbook.sharp_ahead (y := fun i => spread (σ i)-1) hx hm h hK ?_
    (.of_forall fun _ => by rw [sub_self,abs_zero]; exact (exp_pos _).le)
  filter_upwards [he,ht,hs] with i hi ht' hs' using ((hi f _ ht').2 _ hs').2

end Actual

end
end Tidal.Letter
