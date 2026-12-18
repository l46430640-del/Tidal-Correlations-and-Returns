import Tidal.Percentile.Order
import Tidal.Percentile.Windows
import Tidal.Sensor.Single

open Set Filter Topology Real
namespace Tidal.Percentile
noncomputable section
open BianchiIX Entropy Deviation Crossover MeasureTheory Letter
open scoped Classical ENNReal

open Letter.Scan

variable {A C d r x : ℝ} {b : Logbook A C x} {g : Weaver.Metric} {f : Axes b}

theorem at_mark (p : Actual g b) (z : Readings g f) (c : Cut) (i : ℕ) :
    ∃ t ∈ Pulse.arc b.a (b.j i), Tides.event (Pulse.body b.a b.θ t) ∧
      Spectral.recover (sample (f.signal g) c i) =
        Spectral.recover (Tides.S (Pulse.body b.a b.θ t)) := by
  have aux (t) (ht : t ∈ Pulse.arc b.a (b.j i)) (hs : b.stamp c i = b.age t) :
      Spectral.recover (sample (f.signal g) c i) =
        Spectral.recover (Tides.S (Pulse.body b.a b.θ t)) := by
    rw [sample,z.stamps,hs]
    simp only [Spectral.recover,(p.real_axis f (b.geodesic.zero.ge.trans (Pulse.active ht))).1,
      Pulse.number]
  cases c
  · obtain ⟨ht,he⟩ := b.record.hit (b.j i) (b.paired_event i).1
    exact ⟨_,ht,.inl he,aux _ ht rfl⟩
  obtain ⟨ht,he⟩ := b.record.bit i
  exact ⟨_,ht,.inr he,aux _ ht rfl⟩

theorem measured (A C : ℝ) (hd : 0 < d) (hr : 0 < r) :
    ∃ L : ℕ, ∀ {x} {b : Logbook A C x} {g} {f : Axes b},
      Sensor.Clear d b → Actual g b → Readings g f → ∀ c,
        Close r L x (score (f.signal g) c) := by
  obtain ⟨T,hT⟩ := Sharp.accuracy C hd le_rfl (show (1:ℝ) < 2 by norm_num)
  obtain ⟨M,hM⟩ := exists_nat_gt (max T (-log (r*log 2)))
  refine ⟨M+1,?_⟩
  intro x b g f hc p z c i hi
  obtain ⟨t,ht,he,hv⟩ := at_mark p z (c i) i
  have ha := Pulse.active ht
  have hu := b.geodesic.zero.ge.trans ha
  let w : Pulse.Scan C d := ⟨b.a,b.j i,b.track.toControlled,t,b.θ t,ht,hc t hu⟩
  have hw : (M:ℝ) ≤ b.a.T (b.j i-1) :=
    (b.chain.uniform_late M).trans (b.a.time_mono.monotone
      (Nat.le_sub_one_of_lt (b.chain.increasing hi)))
  obtain ⟨hm,hh⟩ := max_lt_iff.mp hM
  have ha' : T ≤ w.a.T (w.j-1) := hm.le.trans hw
  have hu' := b.geodesic.unit _ hu
  have h := hT w ha' he (b.v t) hu'
  dsimp only at h
  rw [(Spectral.recovery (r := w.pose) (ℓ := Frame.lapse w.a.o w.t w.θ)
    (Frame.pose_valid ha (b.θ t)) (Frame.lapse_pos ha _) hu' he).1] at h
  let q := Spectral.recover (Tides.S (Pulse.body b.a b.θ t))
  have hq : |q-Shadow.q b.a.r (b.j i)| ≤ exp (-(1*b.a.T (b.j i))) :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans
        ((le_add_of_nonneg_right (abs_nonneg _)).trans h))
  rw [b.chain.rank,one_mul] at hq
  have hl := hw.trans (b.a.time_mono.monotone (Nat.sub_le _ 1))
  have hv' := hq.trans ((le_log_iff_exp_le (mul_pos hr log_two_pos)).mp (by linarith))
  refine (rank_lip (scale_eq z (c i) i).1.1.le (b.chain.point.iter i).1.1.le).trans ?_
  rw [div_le_iff₀ log_two_pos,hv]
  change |q-1-gaussMap^[i] x| ≤ _
  rwa [sub_sub]

end
end Tidal.Percentile
