import Tidal.Sensor.Resolution
import Tidal.Watch.Burst

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical Matrix

namespace Sensor
open BianchiIX
variable {S : Set ℝ} {d η r : ℝ}

/-- The preceding zero already gives the full exponential lower
rate for area time, uniformly over the marked interval. -/
theorem later (A C : ℝ) (hr : Watch.Regular S) (hb : r < Entropy.h) :
    ∃ L : ℕ, ∀ x ∈ S, ∀ b : Logbook A C x, ∀ i ≥ L, ∀ τ ∈ b.windowAt i,
      exp (r*i) ≤ epoch b τ := by
  obtain ⟨M,hM,hm⟩ := hr.increment
  obtain ⟨n,hn⟩ := hr.lower hb (2*(4*Timing.constant C A+3*M)+3)
  refine ⟨n+1,?_⟩
  intro x hx b i hi τ ht
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have he := arc_order (b.chain.increasing (Nat.lt_succ_self j)) (contains _ _)
    (b.within_arc (b.between ht).1)
  refine le_trans ?_ (b.a.o.T_le (b.a.starts _) he)
  change exp (r*(j.succ:ℝ)) ≤ b.a.T (b.j j)
  rw [← le_log_iff_exp_le (zero_lt_one.trans (b.chain.time_gt _)),Nat.cast_succ]
  have ha := (abs_le.mp (b.chain.close hM (hm _ hx) j)).1
  rw [b.initial,Timing.reading] at ha
  linarith only [ha,hn _ hx j (Nat.succ_le_succ_iff.mp hi)]

theorem accuracy (A C : ℝ) (hd : 0 < d) (hη : 0 < η) (B : ℝ)
    (hr : Watch.Regular S) (hb : r < Entropy.h) :
    ∃ c > 0, ∃ L : ℕ, ∀ {x}, x ∈ S → ∀ {b : Logbook A C x} {g}, Clear d b →
      Actual g b → ∀ i ≥ L, ∀ N, Weighted η B b g i N →
      |Dial.q N-1-gaussMap^[i] x| ≤ exp (-(c*exp (r*i))) := by
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min zero_lt_two hη)
  obtain ⟨m,hm⟩ := resolution A C hd hc (lt_min_iff.mp hc').1 (lt_min_iff.mp hc').2 B
  obtain ⟨k,hk⟩ := later A C hr hb
  refine ⟨c,hc,max m k,?_⟩
  rintro x hx b g h ha i hi N ⟨τ,ht,f,he⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hi
  exact (hm h ha i h₁ τ ht f N he).trans
    (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hk _ hx b _ h₂ _ ht) hc.le)))

theorem decode {x A C y : ℝ} {i n : ℕ} (b : Logbook A C x)
    (he : Watch.Horizon.Matches (gaussMap^[i] x) y n) : Decodes b i n y := by
  refine ⟨he.1,fun j hj => ?_⟩
  rw [b.word_eq,b.digits,bits,Entropy.digit,Entropy.digit,Nat.add_comm i,Function.iterate_add_apply]
  exact he.2 _ hj

/-- One reading can supply exponentially many consecutive bits and
lengths. Its starting position need not be prescribed in advance. -/
theorem reach (A C : ℝ) (hd : 0 < d) (hη : 0 < η) (B : ℝ)
    (hr : Watch.Regular S) (hp : 0 < r) (hb : r < Entropy.h) :
    ∃ L : ℕ, ∀ {x}, x ∈ S → ∀ {b : Logbook A C x} {g}, Clear d b →
      Actual g b → ∀ i ≥ L, ∀ N, Weighted η B b g i N →
      Decodes b i ⌊exp (r*i)⌋₊ (Dial.q N-1) := by
  obtain ⟨v,hv,hv'⟩ := exists_between hb
  obtain ⟨c,hc,m,hm⟩ := accuracy A C hd hη B hr hv'
  obtain ⟨k,hk⟩ := hr.burst hp hv hc
  refine ⟨max m k,?_⟩
  intro x hx b g h ha i hi N he
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hi
  exact decode b (hk _ hx _ h₂ _ (hm hx h ha i h₁ N he))

end Sensor

end
end Tidal.Letter
