import Tidal.Sensor.Boost

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical Matrix

namespace Sensor

structure Shot (A C d : ℝ) where
  x : ℝ
  b : Logbook A C x
  i : ℕ
  t : ℝ
  N : Mat
  during : t ∈ b.band i
  clear : ∀ t ≥ 0, d ≤ |sin (b.θ t)|

variable {A C d : ℝ}

namespace Shot
variable (w : Shot A C d)

def a := w.b.a
def j := w.b.j w.i
def T := w.a.T w.j
def area := w.a.o.T w.t
def phase := Dial.q w.N - 1
def error := w.b.start.G^2 * w.a.o.R w.t^2 * Optics.weight (w.b.tide w.t - w.N)

theorem grows : w.i ≤ w.T := w.b.chain.uniform_late _

theorem window (hd : 0 < d) :
    ∃ n : ℕ, ∀ w : Shot A C d, n ≤ w.i → Window w.a w.j w.t C := by
  obtain ⟨_,_,L,hL⟩ := calibration C hd
  obtain ⟨k,hk⟩ := exists_nat_gt L
  refine ⟨k+1,fun w hw => ?_⟩
  have hk' := lt_of_lt_of_le hk (w.b.chain.uniform_late k)
  have h : L ≤ w.a.T (w.j-1) :=
    hk'.le.trans (w.a.time_mono.monotone (Nat.le_sub_one_of_lt (w.b.chain.increasing hw)))
  have ends (t) (ht : t ∈ w.b.band w.i) (he : event (body w.a w.b.θ t)) :
      Window w.a w.j t C := by
    let p : Pulse.Scan C d := ⟨w.a,w.j,w.b.track.toControlled,t,w.b.θ t,w.b.within_arc ht,
      w.clear _ (w.b.dated ht)⟩
    exact (hL p h).2 he
  rcases le_total w.t (w.a.z w.j) with ht|ht
  · have hw' := ends _ (w.b.first_in w.i) (.inl (w.b.record.hit _ (w.b.paired_event w.i).1).2)
    exact hw'.segment (mem_uIcc.mpr (.inr ⟨w.during.1,ht⟩))
  exact (ends _ (w.b.last_in w.i) (.inr (w.b.record.bit _).2)).segment
    (mem_uIcc.mpr (.inl ⟨ht,w.during.2⟩))

end Shot
end Sensor

end
end Tidal.Letter
