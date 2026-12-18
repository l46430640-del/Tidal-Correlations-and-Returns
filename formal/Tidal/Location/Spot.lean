import Tidal.Calibration.Accuracy
import Tidal.Flux.Twist

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

/-! Use the same exclusion of the two ends at a slower scale.
A point farther than log² T in the sweep coordinate would already
be an endpoint at this scale. -/

variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ} {C δ : ℝ}
variable {t θ : ι → ℝ} {l : Filter ι}

def prev (a : ι → Train) (j : ι → ℕ) (i : ι) := (a i).T (j i-1)
def current (a : ι → Train) (j : ι → ℕ) (i : ι) := (a i).T (j i)

theorem forward (hp : Tendsto (prev a j) l atTop) :
    Tendsto (current a j) l atTop :=
  tendsto_atTop_mono (fun i => (a i).time_mono.monotone (Nat.sub_le _ _)) hp

def slow {u : Ultrafilter ι} {f : ι → ℝ} (hp : Tendsto f u atTop) : Scale ι :=
  ⟨u,fun i => log (f i)^2, (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_log_atTop.comp hp)⟩

theorem slow_time {u : Ultrafilter ι} {f : ι → ℝ} (hp : Tendsto f u atTop) :
    ∃ v, Read (slow hp) f v := by
  apply reader
  intro b hb
  rw [Germ.abs_def]
  apply Germ.coe_le.mpr
  filter_upwards [hp.eventually (eventually_gt_atTop 1),
    (tendsto_log_atTop.comp hp).eventually (eventually_ge_atTop (1/b))] with i hi he
  change |f i| ≤ exp (b*log (f i)^2)
  have ht := zero_lt_one.trans hi
  rw [abs_of_pos ht,← log_le_log_iff ht (exp_pos _),log_exp]
  change 1/b ≤ log (f i) at he
  rw [div_le_iff₀' hb] at he
  linarith only [mul_le_mul_of_nonneg_right he (log_pos hi).le]

/-- A resolved transverse component keeps us away from both ends of the sweep at
every scale that resolves the core. -/
theorem View.brief {x : Core s.K} {h z : s.K} (v : View s a j x t θ h z)
    (hd : 0 < δ) (ha : ∀ᶠ i in s.u, δ ≤ |sin (θ i)|)
    (hz : z ≠ 0) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in s.u, |(a i).o.s (t i)| ≤ c*s.height i := by
  rcases s.u.em (fun i => |(a i).o.s (t i)| ≤ c*s.height i) with hs|hs
  · exact hs
  have hf := tiny (s := s) (f := fun i => |(a i).o.s (t i)|) hc
    (hs.mono fun _ hi => (not_le.mp hi).le)
  have handle (k : ι → ℕ) (hk : ∀ᶠ i in s.u, t i ∈ leg (a i) (k i)) : False := by
    obtain ⟨_,hk',_⟩ := read_dir s a k
    exact hz (compressed hk' hk hd ha hf v.re v.im).2
  exact ((Ultrafilter.eventually_or.mp (v.location.mono fun _ hi => legs hi)).elim
    (handle _) (handle _)).elim

theorem close_in (hc : ∀ᶠ i in l, Controlled (a i) C) (hp : Tendsto (prev a j) l atTop)
    (ht : ∀ᶠ i in l, t i ∈ arc (a i) (j i)) (hd : 0 < δ)
    (ha : ∀ᶠ i in l, δ ≤ |sin (θ i)|) (he : ∀ᶠ i in l, event (atPoint a t θ i)) :
    ∀ᶠ i in l, |(a i).o.s (t i)| ≤ log (prev a j i)^2 := by
  apply ultra
  intro u hu
  let s := slow (hp.mono_left hu)
  have e : Prior s a j C := ⟨hc.filter_mono hu,by
    simpa only [one_mul] using! (hp.mono_left hu).eventually (Selection.log_dominated 2 1),
    slow_time _⟩
  obtain ⟨x,m⟩ := (now e).base
  obtain ⟨h,z,p⟩ := view e m (ht.filter_mono hu) hd (ha.filter_mono hu)
  simpa only [one_mul] using! p.brief hd (ha.filter_mono hu) (p.nonzero (he.filter_mono hu)) one_pos

def onScale {u : Ultrafilter ι} {f : ι → ℝ} (hp : Tendsto f u atTop) : Scale ι :=
  ⟨u,f,hp⟩

theorem launch_prior {u : Ultrafilter ι} (hc : ∀ᶠ i in u, Controlled (a i) C)
    (hp : Tendsto (prev a j) u atTop) : Prior (onScale hp) a j C := by
  obtain ⟨_,ht,_⟩ := Read.top (onScale hp)
  exact ⟨hc,.of_forall fun _ => le_rfl,_,ht⟩

theorem tiny_drift (hc : ∀ᶠ i in l, Controlled (a i) C) (hp : Tendsto (prev a j) l atTop) :
    ∀ᶠ i in l, 2*thin (a i) (j i) ≤ (a i).v (j i) := by
  apply ultra
  intro u hu
  have e := launch_prior (hc.filter_mono hu) (hp.mono_left hu)
  obtain ⟨x,m⟩ := (now e).base
  exact (((Read.two _).mul (fast e)).lt m.P.abs (by rw [mul_zero]; exact m.speed)).mono fun _ hi => hi.le

end
end Tidal.Pulse
