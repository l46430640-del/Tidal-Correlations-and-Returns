import Tidal.Sensor.Shot
import Tidal.Sensor.Noise
import Tidal.Dial.Gaps

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical Matrix

namespace Sensor
open Tidal.Frame BianchiIX
variable {A₀ C d : ℝ} {s : Scale ℕ} {w : ℕ → Shot A₀ C d} {μ : ℕ → ℝ}

def Shot.reference (w : Shot A₀ C d) := max (exp (-2*w.area)) w.error

theorem transmit (ep : Epoch s (fun i => (w i).a) (fun i => (w i).j) C)
    (hw : ∀ᶠ i in s.u, Window (w i).a (w i).j (w i).t C)
    {X : Core s.K} {n D h z : s.K}
    (v : View s (fun i => (w i).a) (fun i => (w i).j) X (fun i => (w i).t)
      (fun i => (w i).b.θ (w i).t) h z)
    (m : Sample s (fun i => body (w i).a (w i).b.θ (w i).t) n X.H D X.P h z) (hz : z ≠ 0)
    (hs : ∀ᶠ i in s.u, s.height i ≤ μ i)
    (hl : ∀ᶠ i in s.u, μ i ≤ Sharp.rate s (fun i => (w i).a) (fun i => (w i).j) (fun i => (w i).t) i)
    (he : ∀ᶠ i in s.u, (w i).error ≤ exp (-(μ i+s.height i))) :
    Sharp.Fast s μ (fun i => (w i).phase-gaussMap^[(w i).i] (w i).x) := by
  let N i := normalized (w i).b (w i).t (w i).N
  have ha i := reduce (b := (w i).b) ((w i).b.dated (w i).during) (w i).N
  have hg : Sharp.Fast s μ (fun i => (w i).error) := by
    apply Sharp.Fast.of_bound
    filter_upwards [he] with i hi
    rw [abs_of_nonneg (show 0 ≤ (w i).error by
      unfold Shot.error
      exact mul_nonneg (by positivity) (sqrt_nonneg _))]
    exact hi
  obtain ⟨hi,hj⟩ := noise m hs (N := N) (Tilt.squeeze (hg.mul ((Read.ofNat s 320).pow 2)) (by
    filter_upwards with i
    rw [abs_of_nonneg (show 0 ≤ Optics.weight _ from sqrt_nonneg _)]
    exact (ha i).2.trans ((le_of_eq (by unfold Shot.error Shot.a; ring)).trans (le_abs_self _))))
  obtain ⟨hn,hq⟩ := stability ep v hw m hz (.of_forall fun i => sign (w i).during) hs hl hi hj
  apply hq.congr
  filter_upwards [hn] with i he
  change Tilt.spread (Pencil.index (Dial.I (N i)) (Dial.J (N i))) -
    Shadow.q (w i).b.a.r ((w i).b.j (w i).i) = _
  rw [← from_roots _ he.1 he.2,(w i).b.chain.rank]
  unfold N
  rw [(ha i).1,Shot.phase,← sub_sub]

end Sensor

namespace Sensor
open Tidal.Frame BianchiIX
variable {A₀ C d : ℝ} {s : Scale ℕ} {w : ℕ → Shot A₀ C d}

/-- Compare the absolute matrix error in the original observer's
units with the geometric error. No limit of the boost is used. -/
theorem capture (hd : 0 < d)
    (hi : Tendsto (fun i => (w i).i) s.u atTop)
    (hb : ∀ᶠ i in s.u, s.height i ≤ Flux.Xi (w i).T)
    (ht : ∃ y, Read s (fun i => (w i).T) y)
    (he : ∀ᶠ i in s.u, (w i).error ≤ exp (-(8*s.height i))) :
    Epoch s (fun i => (w i).a) (fun i => (w i).j) C ∧
    Read s (fun i => (w i).phase-gaussMap^[(w i).i] (w i).x) 0 ∧
    ∀ᶠ i in s.u, |(w i).phase-gaussMap^[(w i).i] (w i).x| ≤
      exp (6*s.height i)*(w i).reference := by
  obtain ⟨n₀,hn⟩ := Shot.window (A := A₀) (C := C) hd
  have hw := (hi.eventually (eventually_ge_atTop n₀)).mono fun i h => hn (w i) h
  have hT : Tendsto (fun i => (w i).T) s.u atTop :=
    tendsto_atTop_mono (fun i => (w i).grows) (tendsto_natCast_atTop_atTop.comp hi)
  have ht₀ := s.top.eventually (eventually_gt_atTop 0)
  have hl : ∀ᶠ i in s.u, 8*s.height i ≤ (w i).T := by
    filter_upwards [hb,ht₀,(tendsto_log_atTop.comp hT).eventually (eventually_ge_atTop 3)]
      with i hh hp hr
    change 3 ≤ log (w i).T at hr
    rw [Flux.Xi,le_div_iff₀ (by positivity)] at hh
    exact (mul_comm ..).le.trans ((mul_le_mul_of_nonneg_left (by nlinarith : 8 ≤ log (w i).T^2)
      hp.le).trans hh)
  have ep : Epoch s (fun i => (w i).a) (fun i => (w i).j) C := by
    refine ⟨hw.mono fun _ h => h.toControlled,?_,ht⟩
    filter_upwards [hl,ht₀] with i hh hp
    change s.height i ≤ (w i).T
    linarith
  refine ⟨ep,?_⟩
  obtain ⟨X,m⟩ := ep.base
  obtain ⟨h,z,n,D,v,p⟩ := central_window ep m hw (fun i => (w i).b.θ (w i).t)
  have hz := v.from_zone (.of_forall fun i => (w i).b.in_zone (w i).during)
  have hc := v.brief hd (.of_forall fun i => (w i).clear _ ((w i).b.dated (w i).during))
    hz (by norm_num : (0:ℝ) < 1/8)
  let μ i := -log (w i).reference-6*s.height i
  have hr (i) : 0 < (w i).reference := (exp_pos _).trans_le (le_max_left ..)
  have ha : ∀ᶠ i in s.u, s.height i ≤ μ i ∧ μ i ≤
      Sharp.rate s (fun i => (w i).a) (fun i => (w i).j) (fun i => (w i).t) i := by
    filter_upwards [ht₀,hc,hw,hl,he] with i hp hy hw' ht' he'
    have hx : |(w i).area-(w i).T| ≤ 5*|(w i).a.o.s (w i).t| :=
      hw'.retained ((w i).b.chain.right _)
    have h₀ := (abs_le.mp hx)
    have hf : log (w i).reference ≤ -(8*s.height i) := (log_le_iff_le_exp (hr i)).mpr
      (max_le (exp_le_exp.mpr (by linarith only [h₀.1,hp,hy,ht'])) he')
    have hu : -2*(w i).area ≤ log (w i).reference :=
      (le_log_iff_exp_le (hr i)).mpr (le_max_left ..)
    change s.height i ≤ μ i ∧ μ i ≤
      2*(min (w i).T (w i).area - |(w i).a.o.s (w i).t| - s.height i)
    unfold μ
    exact ⟨by linarith only [hf,hp],by
      rcases min_choice (w i).T (w i).area with hg|hg <;> rw [hg] <;>
        linarith only [hu,hp,hy,h₀.2]⟩
  have hf := transmit ep hw v p hz (ha.mono fun _ h => h.1) (ha.mono fun _ h => h.2) (by
    filter_upwards [ht₀] with i hp
    refine (le_max_right _ _ : (w i).error ≤ (w i).reference).trans ?_
    apply (log_le_iff_le_exp (hr i)).mp
    unfold μ
    linarith)
  refine ⟨Tilt.residue hf (ha.mono fun _ h => h.1),?_⟩
  filter_upwards [hf.estimate] with i hg
  apply hg.trans_eq
  rw [show -μ i = 6*s.height i+log (w i).reference by unfold μ; ring,exp_add,exp_log (hr i)]

end Sensor

end
end Tidal.Letter
