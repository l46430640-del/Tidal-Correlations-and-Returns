import Tidal.Location.Calibration
import Tidal.Spectrum.Inverse

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

open Spectral

/-! The ratio of measured eigenvalue moduli is exponentially
accurate on every cut, even without a fixed bound for the boost. -/

variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ} {x : Core s.K}
  {t θ : ι → ℝ} {h z : s.K} {δ : ℝ}

theorem View.recover (p : View s a j x t θ h z)
    (he : ∀ᶠ i in s.u, Tides.event (atPoint a t θ i)) :
    Read s (fun i => Spectral.recover (S (atPoint a t θ i))) x.q := by
  rcases s.u.em (fun i => passage (atPoint a t θ i)) with hp|hp
  · have hd := ((p.negative hp).2.2.eq_of_sub (read_hit p.read_q p.sweep.ordered) rfl).abs
    rw [abs_zero] at hd
    have hq := (p.read_q.pow 2).sub (Read.one s)
    have hu := hq.mul hd
    have hv := (hq.pow 2).mul hd
    rw [mul_zero] at hu hv
    apply p.read_q.adjust hv
    filter_upwards [hp,p.location,(Read.one s).lt p.read_q p.sweep.ordered,
      hu.lt (Read.one s) zero_lt_one] with i hi ht hm hn
    have hr : (atPoint a t θ i).valid := pose_valid (active ht) _
    obtain ⟨_,hg,hk⟩ := recovery hr (by norm_num : (0:ℝ)<1)
      (V := ⟨1,0,0,0⟩) (by norm_num [Particle.Velocity.unit]) (.inl hi)
    have hw := absorb hg hm (by rw [hk hi]; exact hn)
    rw [hk hi] at hw
    exact hw
  have hf := (he.and hp).mono fun _ hu => hu.1.resolve_left hu.2
  obtain ⟨_,_,h2,hr⟩ := p.positive hf
  apply (decode hr (hf.mono fun _ hi => hi.2) p.read_q p.sweep.ordered h2).congr
  filter_upwards [hf] with i hi
  rw [Spectral.recover,if_neg (not_lt_of_ge (zero_le_one.trans hi.2.le))]

open Particle

theorem ratio_accuracy (C : ℝ) (hd : 0 < δ) :
    ∃ c > 0, ∃ A : ℝ, ∀ w : Scan C δ, A ≤ w.a.T (w.j-1) → event w.pose →
      ∀ V : Velocity, V.unit →
      let q := ratio (Boost.rest w.pose (lapse w.a.o w.t w.θ) V)
      |q-w.q|+|q-Shadow.q w.a.r w.j| ≤ exp (-(c*w.a.T w.j)) := by
  let err (w : Scan C δ) :=
    let q := Spectral.recover (S w.pose)
    if event w.pose then |q-w.q|+|q-Shadow.q w.a.r w.j| else 0
  obtain ⟨c,hc,he⟩ := uniform (f := err) (forward (start_top C δ)) (by
    intro u hu
    let s := onScale ((forward (start_top C δ)).mono_left hu)
    obtain ⟨_,ht,_⟩ := Read.top s
    have e : Epoch s Scan.a Scan.j C := ⟨.of_forall Scan.good,.of_forall fun _ => le_rfl,_,ht⟩
    rcases u.em (fun w => event w.pose) with hv|hv
    · obtain ⟨x,m⟩ := e.base
      obtain ⟨h,z,p⟩ := focus e m (hv.mp ((scan_window C hd).filter_mono hu)) Scan.θ
      have hr := p.recover hv
      have ha := (hr.eq_of_sub m.read_q rfl).abs.add (hr.eq_of_sub (m.shadow e) rfl).abs
      rw [abs_zero,add_zero] at ha
      exact ha.congr (hv.mono fun w hw => by simp only [err,if_pos hw]; rfl)
    exact (Read.zero s).congr (hv.mono fun w hw => by simp only [err,if_neg hw]))
  obtain ⟨A,hA⟩ := scan_late he
  refine ⟨c,hc,A,fun w hw hh V hV => ?_⟩
  have hm := hA w hw
  simp only [err,if_pos hh] at hm
  dsimp only
  rw [(recovery (r := w.pose) (pose_valid (active w.arc) _) (lapse_pos (active w.arc) _) hV hh).1]
  exact (le_abs_self _).trans hm

end
end Tidal.Pulse
