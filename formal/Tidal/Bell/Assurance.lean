import Tidal.Bell.Rings
import Tidal.Echo.Station

open Set Filter Topology Real MeasureTheory
namespace Tidal.Bell
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Letter
open Budget (joint)
open Alert (Rounded)


variable {A C d B η x y M r s : ℝ} {J w a : ℕ}

/-- Test against the words and counts recorded on two actual
worldlines. The dates need not be known even to exist. -/
theorem Reliable.scan (h : Reliable A C (Data.margin d) B η J)
    {g : Weaver.Metric} {b : Logbook A C x} {e : Logbook A C y}
    {u v : ℝ} {p q : Particle.Velocity} {N P : Tides.Mat} {z : ℕ × ℕ}
    (hb : Echo.Station g b u p d) (he : Echo.Station g e v q d)
    (f : Axes b) (t : Axes e) (i j : ℕ → Scan.Cut)
    (hn : Sensor.Weighted η B b g a N) (hp : Sensor.Weighted η B e g a P)
    (hr : |r-(Dial.q N-1)| ≤ exp (-M)) (hs : |s-(Dial.q P-1)| ≤ exp (-M))
    (hz : read J a M r s = some z) :
    let X := f.signal g
    let Y := t.signal g
    (∀ k < a, Scan.word X i k = Scan.word Y j k ∧ Scan.lengths X i k = Scan.lengths Y j k) →
      First (fun k => Scan.word X i k ≠ Scan.word Y j k) z.1 ∧
      First (fun k => Scan.lengths X i k ≠ Scan.lengths Y j k) z.2 := by
  dsimp only
  rw [(hb.scan f i).1,(he.scan t j).1,(hb.scan f i).2,(he.scan t j).2]
  intro hh
  exact h.sound (x := x) (y := y)
    ⟨_,⟨g,b,N,⟨hb.clearance,hb.toActual⟩,hn,rfl⟩,hr⟩
    ⟨_,⟨g,e,P,⟨he.clearance,he.toActual⟩,hp,rfl⟩,hs⟩
    (fun k hk => Prod.ext (hh k hk).1 (hh k hk).2) hz

/-- The first nonempty answer has at least the guaranteed lead, even
if the instrument, its precision and the launch change at each round. -/
theorem Ready.timely (h : Ready A C d B η x y J w M) (hu : Reliable A C d B η J)
    {p F H : ℕ → ℝ} (hp : M ≤ p (joint x y-w))
    (hr : ∀ a ≤ joint x y-w, Rounded A C d B η x (p a) a (F a))
    (hs : ∀ a ≤ joint x y-w, Rounded A C d B η y (p a) a (H a)) :
    Online.Timely (fun a => read J a (p a) (F a) (H a)) w (gap x y,Echo.splitAt x y) := by
  let run a := read J a (p a) (F a) (H a)
  have ht : run (joint x y-w) ≠ none := by
    unfold run
    rw [h.answer _ hp _ _ (hr _ le_rfl) (hs _ le_rfl)]
    simp
  have h₀ : ∃ a, run a ≠ none := ⟨_,ht⟩
  have ha : Nat.find h₀ ≤ joint x y-w := Nat.find_min' h₀ ht
  obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp (Nat.find_spec h₀)
  refine ⟨_,(Nat.add_le_add_right ha w).trans_eq (Nat.sub_add_cancel h.space),?_,
    fun b hb => not_not.mp (Nat.find_min h₀ hb)⟩
  have hv := hu.sound (hr _ ha) (hs _ ha)
    (Alert.matching h.bits h.digits (ha.trans (Nat.sub_le ..))) hz
  have he : z = (gap x y,Echo.splitAt x y) :=
    Prod.ext (first_eq (P := differs x y) hv.1).symm
      (first_eq (P := fun i => digit x i ≠ digit y i) hv.2).symm
  exact hz.trans (congrArg some he)

end
end Tidal.Bell
