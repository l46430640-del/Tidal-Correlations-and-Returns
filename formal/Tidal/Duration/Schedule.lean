import Tidal.Duration.Dial

open Set Filter Topology Real
namespace Tidal.Duration
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Tidal.Data
open scoped Classical

open Timing Watch Shadow Crossover

variable {a : Train} {j : ℕ → ℕ} {x C K M g t c τ : ℝ}
  {u : ℝ → Velocity} {θ : ℝ → ℝ}

def slot (a : Train) (i : ℕ) := Icc (a.z (i-1)) (a.z (i+1))

structure Schedule (a : Train) (j : ℕ → ℕ) where
  bit : ℕ → ℝ
  hit : ℕ → ℝ
  initial : ℕ
  partialHit : initial ≤ 1
  begin : ∀ i, a.o.a ≤ hit i
  interlace : ∀ k, hit (j k) ≤ bit k ∧ bit k ≤ hit (j k+1)
  ordered : Monotone hit
  sorted : Monotone bit
  localize : ∀ k, bit k ∈ slot a (j k)

theorem energy (e : Chain a x j C) {k : ℕ} (ht : t ∈ slot a (j k)) :
    |log (a.o.h t)+time x k| ≤ 2*|log (a.T 0)|+34 := by
  have h0 : 2 ≤ j k := by rw [← e.initial]; exact e.increasing.monotone (Nat.zero_le k)
  have hx := (a.starts _).trans ht.1
  have hl := log_le_log (Chain.energy_pos _) (a.o.h_le hx ht.2)
  have hu := log_le_log (a.o.hpos hx) (a.o.h_le (a.starts _) ht.1)
  change log (a.o.h t) ≤ log (a.H (j k-1)) at hu
  have h1 := (e.step (j k-1)).1
  rw [Nat.sub_add_cancel (by omega)] at h1
  have h2 := (e.step (j k)).1
  rw [abs_le]
  constructor <;> linarith only [h1,h2,hl,hu,le_abs_self (log (a.T 0)),
    (abs_le.mp (e.energy_time k)).1,(abs_le.mp (e.energy_time k)).2,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

namespace Schedule

variable (s : Schedule a j)

theorem start (k : ℕ) : a.o.a ≤ s.bit k :=
  (s.begin (j k)).trans (s.interlace k).1

def observe (f : ℝ → ℝ) (hf : MonotoneOn f (Ici a.o.a)) (c : ℝ) : Stream j where
  era k := dial c (f (s.bit k))
  passage i := dial c (f (s.hit i))
  missed := s.initial
  partialPulse := s.partialHit
  bits := fun _ _ h => increasing c (hf (s.start _) (s.start _) (s.sorted h))
  pulses := fun _ _ h => increasing c (hf (s.begin _) (s.begin _) (s.ordered h))
  left k := increasing c (hf (s.begin _) (s.start _) (s.interlace k).1)
  right k := increasing c (hf (s.start _) (s.begin _) (s.interlace k).2)

theorem observes (f : ℝ → ℝ) (hf : MonotoneOn f (Ici a.o.a)) (c : ℝ)
    (h : Tail a.o C) (e : Chain a x j C) (hm : 0 ≤ M) (hx : Calm M x)
    (hk : 0 < K) (hy : ∀ k, Range K (a.o.T (s.bit k)) (f (s.bit k))) :
    Close (2*overhead (a.T 0) C K M c+6) x (s.observe f hf c).era :=
  fun k => at_event h (s.start k) hm hx hk (hy k) c k (energy e (s.localize k))

theorem clock_mono (h : Tail a.o C) (v : Geodesic a.o θ u) :
    MonotoneOn (fun t => -log (left a.o θ u t)) (Ici a.o.a) := by
  rw [v.zero]
  exact fun _ ht _ hr htr => neg_le_neg (log_le_log ((finishes h v).2 _ hr).1
    ((order v).antitoneOn ht hr htr))

def watch (h : Tail a.o C) (v : Geodesic a.o θ u) (τ : ℝ) :=
  s.observe _ (clock_mono h v) (log τ)

theorem watch_close (h : Tail a.o C) (v : Geodesic a.o θ u) (τ : ℝ) (hs : a.o.s 0 = 0)
    (e : Chain a x j C) (hm : 0 ≤ M) (hx : Calm M x) (hg : (u 0).G ≤ g) :
    Close (2*overhead (a.T 0) C (B C g) M (log τ)+6) x (s.watch h v τ).era := by
  have hp := (v.unit _ le_rfl).1.trans_le hg
  apply s.observes _ _ _ h e hm hx (by unfold B; positivity)
  intro k
  obtain ⟨hl,hu⟩ := clock_range h v hs (v.zero.ge.trans (s.start k)) hg
  exact ⟨by linarith only [hl,(h.large _ (s.start k)).1],hu⟩

theorem watch_lt (h : Tail a.o C) (v : Geodesic a.o θ u) (hp : 0 < τ)
    {L : ℝ} (hl : 0 < L) (hL : 1 < log L) (k : ℕ) :
    (s.watch h v τ).era k < sL L ↔ τ/L < left a.o θ u (s.bit k) := by
  have hd := ((finishes h v).2 _ (v.zero.ge.trans (s.start k))).1
  change dial (log τ) (-log (left a.o θ u (s.bit k))) < _ ↔ _
  rw [reading_lt hL,← log_lt_log_iff (div_pos hp hl) hd,log_div hp.ne' hl.ne']
  constructor <;> intro he <;> linarith

end Schedule

theorem Schedule.exact_reading (s : Schedule a j) (h : Tail a.o C)
    (v : Geodesic a.o θ u) (hp : 0 < τ) {k : ℕ} (hk : 0 < (s.watch h v τ).era k) :
    (s.watch h v τ).era k = log (log (τ/left a.o θ u (s.bit k))) := by
  have hd := ((finishes h v).2 _ (v.zero.ge.trans (s.start k))).1
  let y := log τ + -log (left a.o θ u (s.bit k))
  change 0 < log (max 1 y) at hk
  change log (max 1 y) = _
  have he : 1 ≤ y := le_of_not_ge fun h' => by rw [max_eq_left h',log_one] at hk; exact lt_irrefl _ hk
  rw [max_eq_right he,log_div hp.ne' hd.ne',sub_eq_add_neg]

theorem Schedule.limit (s : Schedule a j) (h : Tail a.o C)
    (v : Geodesic a.o θ u) (hp : 0 < τ) (hs : a.o.s 0 = 0)
    (e : Chain a x j C) {S : Set ℝ} (hr : Watch.Regular S) (hx : x ∈ S) :
    Tendsto (fun k => log (log (τ/left a.o θ u (s.bit k)))/k)
      atTop (𝓝 Entropy.h) := by
  obtain ⟨M,hm,hc⟩ := hr.increment
  have he := s.watch_close h v τ hs e hm (hc x hx) le_rfl
  have ht := (s.watch h v τ).era_top hr hx he
  apply (Timing.limit (Z := fun _ => x) (N := id) (A := (s.watch h v τ).era)
    hr (.of_forall fun _ => hx) tendsto_id (.of_forall he)).congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with k hk
  rw [s.exact_reading h v hp hk]
  rfl

end
end Tidal.Duration
