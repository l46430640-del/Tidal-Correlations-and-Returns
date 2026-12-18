import Tidal.Advance.Budget
import Tidal.Cost.Window

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant Spectral
open scoped Classical

variable {A C x : ℝ} {b : Logbook A C x} {i : ℕ} {t : ℝ} {s : Scale ℕ}

namespace Logbook
variable (b)

/-- From the announcing passage through the era crossing, inclusive. -/
def band (i : ℕ) := Icc (b.w.hit (b.j i)) (b.w.bit i)

theorem ordered (i : ℕ) : b.w.hit (b.j i) < b.w.bit i :=
  (b.track.full _).earlier (b.record.hit _ (b.paired_event i).1) (b.record.bit i)

theorem within_arc (ht : t ∈ b.band i) : t ∈ arc b.a (b.j i) :=
  ⟨(b.record.hitArc _).1.trans ht.1,ht.2.trans (b.record.bit i).1.2⟩

theorem in_zone (ht : t ∈ b.band i) :
    zone (origin b.a (b.j i)) (body b.a b.θ t) := by
  have h := b.track.full (b.j i)
  have hp := b.record.hit _ (b.paired_event i).1
  have he := b.record.bit i
  obtain ⟨_,_,_,_,ha,_⟩ := h.at_pass hp.1 hp.2
  obtain ⟨_,_,_,_,hr,⟨_,hb⟩,_⟩ := h.at_end he.1 he.2
  refine ⟨?_,Or.inr ⟨hr,?_⟩⟩
  · rcases ht.1.eq_or_lt with h'|h'
    · subst t; exact ha.le
    exact (h.strip.lower.forward hp.1 (b.within_arc ht) h' ha.le).le
  rcases ht.2.eq_or_lt with h'|h'
  · subst t; exact hb.le
  exact le_of_not_gt fun hw => hb.not_ge
    ((h.reverse hr).upper.forward (b.within_arc ht) he.1 h' hw.le).le

theorem band_windows :
    ∀ᶠ i in atTop, ∀ t ∈ b.band i, Window b.a (b.j i) t C := by
  filter_upwards [b.announcements.wide,b.era.wide] with i hp he t ht
  rcases le_total t (b.a.z (b.j i)) with h|h
  · exact hp.segment (mem_uIcc.mpr (Or.inr ⟨ht.1,h⟩))
  exact he.segment (mem_uIcc.mpr (Or.inl ⟨h,ht.2⟩))

theorem gauge_increasing :
    ∀ᶠ i in atTop, StrictMonoOn (gauge b.a (b.j i) b.θ) (b.band i) := by
  let _ : ∀ i, Nonempty (b.band i) :=
    fun i => ⟨⟨_,le_rfl,(b.ordered i).le⟩⟩
  suffices h : ∀ᶠ i in atTop, ∀ p : b.band i,
      0 < deriv (gauge b.a (b.j i) b.θ) p by
    filter_upwards [h] with i hi
    exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((b.track.full _).cont.2.mono fun _ ht => b.within_arc ht)
      fun t ht => hi ⟨t,interior_subset ht⟩
  apply lift_forall
  intro u hu p
  let f := fun i => (p i : ℝ)
  have hv := visit (t := f) ((forward b.era.late).mono_left hu)
    ((b.band_windows.filter_mono hu).mono fun i h => h _ (p i).2)
  obtain ⟨X,h,z,n,v,_,_⟩ := hv.read b.particle
  have hz := v.from_zone (.of_forall fun i => b.in_zone (p i).2)
  choose w hw using fun i =>
    ((b.track.full _).speed _ (b.within_arc (p i).2)).2
  filter_upwards [v.positive_speed (v := w)
    (.of_forall fun i => (hw i).1) hz] with i hi
  rw [(Pulse.dy (b.within_arc (p i).2) (hw i).2).deriv]
  exact hi

theorem first_in (i : ℕ) : (b.w.hit ∘ b.j) i ∈ b.band i :=
  ⟨le_rfl,(b.ordered i).le⟩

theorem last_in (i : ℕ) : b.w.bit i ∈ b.band i :=
  ⟨(b.ordered i).le,le_rfl⟩

structure Zoom (s : Scale ℕ) : Prop where
  sub : ↑s.u ≤ (atTop : Filter ℕ)
  small : ∀ᶠ i in s.u, s.height i ≤ Flux.Xi (b.a.T (b.j i))
  reads : ∃ v, Read s (fun i => b.a.T (b.j i)) v

def budget (s : Scale ℕ) (i : ℕ) := 2*b.a.T (b.j i)-6*s.height i

/- Six extra heights absorb both end errors and the change of area time. -/
namespace Zoom
variable {b} (h : b.Zoom s) {f : ℕ → ℝ}

include h

theorem large : ∀ᶠ i in s.u, s.height i ≤ b.budget s i := by
  have ht := (forward b.era.late).mono_left h.sub
  filter_upwards [h.small,s.top.eventually (eventually_gt_atTop 0),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 2)] with i hi hh hl
  change 2 ≤ log (b.a.T (b.j i)) at hl
  rw [Flux.Xi,le_div_iff₀ (by positivity)] at hi
  unfold budget
  nlinarith [mul_le_mul_of_nonneg_left (show 4 ≤ log (b.a.T (b.j i))^2 by nlinarith) hh.le]

theorem visit_at (hf : ∀ i, f i ∈ b.band i) : Visit s b.a b.j f C := by
  have hp := Cost.resize b.announcements h.sub h.small h.reads
  have he := Cost.resize b.era h.sub h.small h.reads
  have hw := (b.band_windows.filter_mono h.sub).mono fun i hi => hi _ (hf i)
  have hv := visit ((forward b.era.late).mono_left h.sub) hw
  refine ⟨hp.epoch,hw,?_⟩
  filter_upwards [hp.starts,he.starts,hv.starts,h.small] with i ha hd h₁ h₂
  have hc : |b.a.o.s (f i)| ≤ s.height i/8 := by
    rcases le_total (f i) (b.a.z (b.j i)) with ht|ht
    · exact (Pulse.inner (b.record.hitArc _) (mem_uIcc.mpr
        (Or.inr ⟨(hf i).1,ht⟩))).2.trans ha.center
    exact (Pulse.inner (b.record.bit i).1 (mem_uIcc.mpr
      (Or.inl ⟨ht,(hf i).2⟩))).2.trans hd.center
  change Start b.a.o (Flux.Xi (b.a.T (b.j i))) (f i) at h₁
  exact ⟨h₁.active,ha.pos,h₂.trans h₁.large,hc,by linarith only [h₁.cool,h₂]⟩

theorem close_time (hf : ∀ i, f i ∈ b.band i) :
    ∀ᶠ i in s.u, |b.a.o.T (f i)-b.a.T (b.j i)| ≤ s.height i := by
  have v := h.visit_at hf
  filter_upwards [v.starts,v.window] with i ha hw
  exact (hw.retained (b.chain.right i)).trans (by linarith only [ha.center,ha.pos])

theorem enough (hf : ∀ i, f i ∈ b.band i) :
    ∀ᶠ i in s.u, b.budget s i + s.height i ≤
      Sharp.rate s (fun _ => b.a) b.j f i := by
  filter_upwards [(h.visit_at hf).starts,h.close_time hf] with i ha hd
  have hm : b.a.T (b.j i)-s.height i ≤ min (b.a.T (b.j i)) (b.a.o.T (f i)) :=
    le_min (sub_le_self _ ha.pos.le) (by linarith only [(abs_le.mp hd).1])
  unfold budget Sharp.rate
  linarith only [ha.center,ha.pos,hm]

open Sharp

theorem shorten (hf : ∀ i, f i ∈ b.band i) {g : ℕ → ℝ}
    (hg : Fast s (rate s (fun _ => b.a) b.j f) g) : Fast s (b.budget s) g := by
  apply Fast.of_bound
  filter_upwards [hg.estimate,h.enough hf] with i hi he
  exact hi.trans (exp_le_exp.mpr (neg_le_neg he))

theorem edge (hf : ∀ i, f i ∈ b.band i)
    (he : ∀ i, event (body b.a b.θ (f i))) :
    Fast s (b.budget s) (fun i => Sharp.position (origin b.a (b.j i)) (body b.a b.θ (f i))) := by
  have v := h.visit_at hf
  obtain ⟨X,y₀,z,n,p,M,_⟩ := v.read b.particle
  have hz := p.from_zone (.of_forall fun i => b.in_zone (hf i))
  obtain ⟨u,w,y,m⟩ := approximate v.epoch p.toAnchor v.window M hz
  exact h.shorten hf (sharp_position v.epoch p m (.of_forall he))

theorem first_fast :
    Fast s (b.budget s) (fun i =>
      gauge b.a (b.j i) b.θ (b.w.hit (b.j i))-(origin b.a (b.j i)).first) := by
  have hp := fun i => (b.record.hit _ (b.paired_event i).1).2
  apply (h.edge b.first_in (fun i => .inl (hp i))).congr
  filter_upwards with i
  rw [Sharp.position,Sharp.target,Function.comp_apply,if_pos (hp i)]
  rfl

theorem last_fast :
    Fast s (b.budget s) (fun i =>
      gauge b.a (b.j i) b.θ (b.w.bit i)-(origin b.a (b.j i)).last) := by
  have he := fun i => (b.record.bit i).2
  apply (h.edge b.last_in (fun i => .inr (he i))).congr
  filter_upwards with i
  have hn : ¬passage (body b.a b.θ (b.w.bit i)) :=
    fun hp => (not_lt_of_ge zero_le_one) ((he i).2.trans hp.2)
  rw [Sharp.position,Sharp.target,if_neg hn]
  rfl

end Zoom
end Logbook

end
end Tidal.Letter
