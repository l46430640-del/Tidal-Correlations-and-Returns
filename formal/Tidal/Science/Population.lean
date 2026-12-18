import Tidal.Liouville.Population
import Tidal.Science.Background

open Set Filter Topology Real
namespace Tidal.Letter.Population
noncomputable section
open Turn Shadow Pulse Tides Particle Particle.Sky MeasureTheory Instant
open scoped Classical

/-! The selected backgrounds start on a null section for radial volume.
Use canonical launch volume on each background separately. -/

def Crossings (T : ℝ → ℝ) (M : ℝ → Mat) : Prop :=
  (∃ᶠ t in atTop, (special (M t)).im = 0 ∧ (special (M t)).re < 0) ∧
  (∃ᶠ t in atTop, (special (M t)).im = 0 ∧ 1 < (special (M t)).re) ∧
  (∀ᶠ t in atTop, Matrix.trace (M t ^ 2) ≠ 0 ∧
    (Spectral.Outside (special (M t)) →
      ∃ d ≠ 0, HasDerivAt (fun u => (special (M u)).im) d t)) ∧
  let F := atTop ⊓ 𝓟 {t | Spectral.Outside (special (M t))}
  Accurate F T (fun t => Optics.balance (M t)) ∧
  Tendsto (fun t => Optics.balance (M t)) F (𝓝 1)

private theorem lateArc (a : Train) :
    ∃ i : ℝ → ℕ, Tendsto i atTop atTop ∧ ∀ᶠ t in atTop, t ∈ arc a (i t) := by
  choose i hi using fun t => Pulse.cover (le_max_left (a.z 0) t)
  have h : ∀ᶠ t in atTop, t ∈ arc a (i t) :=
    (eventually_ge_atTop (a.z 0)).mono fun t ht => by simpa [max_eq_right ht] using hi t
  refine ⟨i,tendsto_atTop.mpr fun n => ?_,h⟩
  filter_upwards [h,eventually_ge_atTop (a.z n)] with t ht hn
  exact le_of_not_gt fun he =>
    (ht.2.trans_lt (Pulse.top a _).1.2).not_ge (((zeroes a).monotone he).trans hn)

variable {a : Train} {C x : ℝ} {j : ℕ → ℕ} {m : Particle.Mark}
    {p : ℝ → Plane} {q : Plane} {M : ℝ → Mat}

private theorem allCuts (hc : Controlled a C) (hj : Timing.Chain a x j C)
    (hf : Particle.Flight a.o m p) (hv : Liouville.Arrives a.o m p q)
    (hp : q 1 ≠ 0) (hs : sin (q 0) ≠ 0)
    (hM : ∀ t ≥ 0, M t = imageAt a m p t) : Crossings a.o.T M := by
  let θ t := p t 0
  have hg := hf.projects
  let d := |sin (q 0)|/2
  have hd : 0 < d := half_pos (abs_pos.mpr hs)
  have hx := (continuous_sin.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hv.tends 0)).abs
  have hb : ∀ᶠ t in atTop, d ≤ |sin (θ t)| :=
    (hx.eventually_const_lt (half_lt_self (abs_pos.mpr hs))).mono fun _ h => h.le
  have hz := (Orbit.sequence_atTop a.chain).comp (tendsto_sub_atTop_nat 1)
  have ht : ∀ᶠ k in atTop, Through a k θ d := by
    obtain ⟨B,hB⟩ := eventually_atTop.mp hb
    obtain ⟨L,hL⟩ := threshold (verify C hd)
    filter_upwards [hz.eventually (eventually_ge_atTop B),
      (a.diverges.comp (tendsto_sub_atTop_nat 1)).eventually (eventually_ge_atTop L)]
      with k hk hl
    exact ⟨hL ⟨a,k,hc⟩ hl,fun t h => ⟨hB t (hk.trans ((left a k).1.trans h.1)),
      travels (a := a) hg t (active h)⟩⟩
  have he (t) (h : 0 ≤ t) : special (M t) = S (body a θ t) := by
    rw [hM t h]
    have ha := hf.zero.le.trans h
    exact Boost.index (hg.unit t h) (Frame.pose_valid ha _) (Frame.lapse_pos ha _)
  have many (R : ℝ) : ∃ k, Through a k θ d ∧ k ≠ 0 ∧ R ≤ a.z (k-1) ∧ 1/2 < a.r k := by
    obtain ⟨n,hn⟩ := (hj.increasing.tendsto_atTop.eventually
      (ht.and ((eventually_gt_atTop 0).and (hz.eventually (eventually_ge_atTop R))))).exists
    exact ⟨j n,hn.1,hn.2.1.ne',hn.2.2,hj.right n⟩
  obtain ⟨i,hi,ha⟩ := lateArc a
  have hk := hi.eventually ht
  refine ⟨frequently_atTop.mpr ?_,frequently_atTop.mpr ?_,?_,?_⟩
  · intro R
    obtain ⟨k,hk,hn,hR,_⟩ := many R
    obtain ⟨t,⟨hu,h⟩,_⟩ := hk.passage_once hn
    exact ⟨t,hR.trans ((left a k).1.trans hu.1), by rw [he _ (hf.zero.ge.trans (active hu))]; exact h⟩
  · intro R
    obtain ⟨k,hk,hn,hR,hr⟩ := many R
    obtain ⟨t,⟨hu,h⟩,_⟩ := (hk.end_once hn).mpr hr
    exact ⟨t,hR.trans ((left a k).1.trans hu.1), by rw [he _ (hf.zero.ge.trans (active hu))]; exact h⟩
  · filter_upwards [ha,hk,eventually_gt_atTop 0] with t h₁ h₂ h₃
    obtain ⟨_,_,hu,_⟩ := h₂.inspect h₁
    refine ⟨?_,fun h => ?_⟩
    · rw [hM _ h₃.le]
      exact (Boost.regular (hg.unit t h₃.le) (Frame.pose_valid (active h₁) _)
        (Frame.lapse_pos (active h₁) _)).mpr hu
    rw [Spectral.Outside,he t h₃.le] at h
    obtain ⟨r,hr,hr'⟩ := h₂.transverse h₁ (h.2.imp (And.intro h.1) (And.intro h.1))
    refine ⟨r,hr,hr'.congr_of_eventuallyEq ?_⟩
    exact (lt_mem_nhds h₃).mono fun u hu => congrArg Complex.im (he u hu.le)
  let F := atTop ⊓ 𝓟 {t | Spectral.Outside (special (M t))}
  have hl : F ≤ atTop := inf_le_left
  have hu : ∀ᶠ t in F, Spectral.Outside (special (M t)) :=
    (show F ≤ 𝓟 _ from inf_le_right) (mem_principal.mpr (Subset.refl _))
  have w : Series a p C d F i id := by
    refine ⟨hc,((a.diverges.comp (tendsto_sub_atTop_nat 1)).comp hi).mono_left hl,
      ha.filter_mono hl,hd,hb.filter_mono hl,?_⟩
    filter_upwards [hu,(eventually_ge_atTop 0).filter_mono hl] with t h h0
    rw [Spectral.Outside,he t h0] at h
    exact h.2.imp (And.intro h.1) (And.intro h.1)
  have hw := w.equal (a := m) ⟨hc.tail,hf,Uniqueness.polynomial hc.tail hf hv (.inr (.inr hp))⟩
  have heq : ∀ᶠ t in F, M t = imageAt a m p t :=
    ((eventually_ge_atTop 0).filter_mono hl).mono hM
  obtain ⟨c,hc,hc'⟩ := hw
  have hr : Accurate F a.o.T (fun t => Optics.balance (M t)) :=
    ⟨c,hc,(hc'.and heq).mono fun _ ⟨h,h'⟩ => by simpa only [h',id] using h⟩
  exact ⟨hr,hr.tends w.late_time⟩

variable {δ d σ l c : ℝ} {u : Flux.Base} {D : Set ℝ}
    (b : Family δ d C σ l c u D)

def Reads (g : Weaver.Metric) (o : Orbit) (m : Particle.Mark) (z : Plane) :=
  let p := Particle.path o m z
  let θ := fun t => p t 0
  let v := velocity o m p
  (∀ ξ₀ η₀, ∃ ξ η, ξ 0 = ξ₀ ∧ η 0 = η₀ ∧ Vacuum.Fall g o.T ξ η θ (proper o θ v) v) ∧
  Liouville.Fast v ∧
  Crossings o.T (fun t => Vacuum.reading g (Weaver.radius (o.T t,θ t)) (v t))

theorem regular {m : Particle.Mark} {z : Plane}
    (hz : Liouville.endpoint (b.f 0).o m z 1 ≠ 0 ∧ sin (Liouville.endpoint (b.f 0).o m z 0) ≠ 0) :
    Reads (b.world 0).g (b.f 0).o m z := by
  let o := (b.f 0).o
  have ha := b.experiment.base.1
  have hc := controlled b.setup.family b.selection.base ha
  obtain ⟨j,hj⟩ := Timing.chain b.setup.family b.selection.base ha
  have hp := flies ha.start m z
  have hh := Liouville.arrival hc.tail ha.start m z
  have hr : Domain.patch (b.world 0).space o c (fun t => Particle.path o m z t 0) :=
    fun _ _ => Eventually.of_forall fun _ ht => b.radial_background ht _
  unfold Reads
  intro p θ v
  have hg := hp.projects
  refine ⟨Vacuum.fall (b.world 0).regular hr hg,hh.fast hc.tail hz.1,?_⟩
  exact allCuts hc hj hp hh hz.1 hz.2 fun _ ht =>
    Vacuum.measures (b.world 0).regular hr hg ht

/-- Fix both Killing momenta arbitrarily, even at zero. Only the initial
angle and its conjugate momentum need to be typical. -/
theorem fibre (r s : ℝ) :
    let o := (b.f 0).o
    ∀ᵐ z ∂volume, Reads (b.world 0).g o (Particle.mark o c r s) z := by
  have ha := b.experiment.base.1
  have ht := Data.tail b.setup.family b.selection.base ha
  exact (Liouville.generic ht ha.start _).mono fun _ => regular b

/-- Canonical six-dimensional launch volume. -/
theorem background :
    let o := (b.f 0).o
    ∀ᵐ z : Plane × Liouville.Launch ∂volume,
      Reads (b.world 0).g o (Particle.mark o c (z.2.1 0) (z.2.1 1)) z.2.2 := by
  intro o
  have ha := b.experiment.base.1
  have h := Liouville.regular_ae (Data.tail b.setup.family b.selection.base ha)
    ha.start (c-2*o.h o.a)
  exact (Measure.quasiMeasurePreserving_snd.ae h).mono fun _ hz => regular b hz

end
end Tidal.Letter.Population
