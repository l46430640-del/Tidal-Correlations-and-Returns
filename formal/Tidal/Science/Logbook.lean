import Tidal.Science.Choice

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! A record consists of a geodesic and the ordered enumeration
of the two curvature cuts. Its parameters are the initial area
time, a common bound, and the phase of the first complete era. -/

structure Logbook (A C x : ℝ) where
  a : Train
  j : ℕ → ℕ
  θ : ℝ → ℝ
  v : ℝ → Particle.Velocity
  w : Duration.Schedule a j
  d : ℝ
  initial : a.T 0 = A
  clear : 0 < d
  geodesic : Particle.Geodesic a.o θ v
  track : Cutoff.Track a θ C d
  chain : Timing.Chain a x j C
  record : Record a j θ w

variable {A C x y z τ ε L : ℝ} {D : Set ℝ} {Y : ℝ → ℝ}

def bits (x : ℝ) (k : ℕ) := bit (gaussMap^[k] x)

namespace Logbook
variable (b : Logbook A C x)

def word := observed b.a b.θ b.w
def reading := estimate b.a b.θ b.w
def rank (i : ℕ) := Ranks.rank (b.reading i)
def start := b.v 0

def events (k : ℕ) :=
  {t | t ∈ Ioo (b.w.bit k) (b.w.bit (k+1)) ∧ Tides.passage (body b.a b.θ t)}
def length (k : ℕ) := (b.events k).ncard

theorem word_eq : b.word = bits x := b.record.word b.chain b.track.full

theorem follows : Ranks.Follows x b.reading :=
  (b.record.follows b.chain b.track.toControlled b.track.full b.clear).1

theorem hits (k : ℕ) : b.events k = b.w.hit '' (↑(Finset.Ioc (b.j k) (b.j (k+1))) : Set ℕ) := by
  have he := (b.record.lengths b.chain b.track.full k).2
  ext t
  constructor
  · rintro ⟨ht,hp⟩
    obtain ⟨i,_,rfl⟩ := (b.record.all_pass (b.track.launch.le.trans
      ((b.w.start k).trans ht.1.le))).mp hp
    exact ⟨i,(he i).mpr ht,rfl⟩
  rintro ⟨i,hi,rfl⟩
  have hl := (Finset.mem_Ioc.mp hi).1
  have hm := b.w.partialHit
  have hn := first_two b.chain k
  exact ⟨(he i).mp hi,(b.record.hit i (by omega)).2⟩

theorem digits : b.length = digit x := by
  funext k
  have hi := (b.record.chronology b.chain b.track.full).1.injective
  rw [length,b.hits,hi.injOn.ncard_image,Set.ncard_coe_finset]
  exact (b.record.lengths b.chain b.track.full k).1

theorem same (c : Logbook A C x) : b.word = c.word ∧ b.length = c.length :=
  ⟨b.word_eq.trans c.word_eq.symm,b.digits.trans c.digits.symm⟩

theorem zero : b.a.o.s 0 = 0 := by
  have hh := (b.a.chain 0).left
  rwa [b.track.launch,b.geodesic.zero] at hh

theorem path : Data.Path b.a.o b.θ := by
  apply Data.path b.track.tail
  intro t ht
  obtain ⟨v,hv,he⟩ := travels b.geodesic t ht
  refine ⟨_,he,?_⟩
  rw [abs_mul,abs_of_pos (b.a.o.rpos ht)]
  exact mul_le_of_le_one_right (b.a.o.rpos ht).le hv

theorem first_bit : b.j 0 = 2 := b.chain.initial

theorem future {f : ℕ → ℝ} (hx : Watch.Typical x)
    (hf : ∀ᶠ k in atTop, |f k-(2^b.rank k-1)| ≤ 1/10^(k+1)) :
    Tendsto (fun k => Watch.common Watch.future (f k) (1/10^(k+1))/((k:ℝ)+1))
      atTop (𝓝 (log 10/h)) ∧
    ∀ᶠ k in atTop, let e := 1/(10:ℝ)^(k+1)
      let n := Watch.common Watch.future (f k) e
      n ∈ Watch.disputed Watch.future (f k) e ∧
      ∀ y ∈ Watch.input (f k) e, ∀ i < n, Watch.future y i = b.word (k+(i+1)) := by
  apply b.record.forecast b.chain b.track.toControlled b.track.full b.clear hx
  filter_upwards [hf] with k hk
  rwa [rank,reading,estimate_rank b.record] at hk

end Logbook

end
end Tidal.Letter
