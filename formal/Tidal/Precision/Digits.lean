import Tidal.Precision.Price

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky Tidal.Data

open Flux
variable {ι : Type} {l : Filter ι} {b : Train} {a : Mark} {p : ℝ → Plane}
  {C δ : ℝ} {t : ι → ℝ} {j : ι → ℕ} {W : ι → Mat} {T : ι → ℝ}
variable {o : Orbit}

theorem Price.bounds (h : Price l o t W)
    (hw : Tail o C) (ht : ∀ᶠ i in l, o.a ≤ t i) :
    ∀ᶠ i in l, 3*o.T (t i) ≤ -log (radius (W i)) ∧
      Duration.Range (5+16*|C|) (o.T (t i)) (-log (radius (W i))) := by
  filter_upwards [h 1 one_pos,ht] with i hi he
  have hl := Duration.log_ge_one hw he
  have hn : 1 ≤ o.T (t i) := (one_le_two.trans (hw.large _ he).1)
  have hp := zero_le_one.trans hn
  have hz : Xi (o.T (t i)) ≤ o.T (t i) := div_le_self hp (one_le_pow₀ hl)
  have ho : o.φ (t i) ≤ 1 := by
    have hu := (Real.sqrt_le_iff.mp ((phi_le he).trans (Duration.third hw he))).2
    linarith
  have h₀ := Real.log_nonpos (o.φpos he).le ho
  have h₁ : -log (o.φ (t i)) ≤ 8*|C| *o.T (t i)*log (o.T (t i))^3 := by
    refine (neg_le_abs _).trans (le_trans (show _ ≤ 8*C*o.T (t i)*log (o.T (t i))^3 from
      (hw.rough _ he).twist) ?_)
    gcongr
    exact le_abs_self _
  have h₂ := le_mul_of_one_le_right hp (one_le_pow₀ hl (n := 3))
  rcases abs_le.mp hi.2 with ⟨hs,hu⟩
  refine ⟨?_,?_,?_⟩ <;> linarith

open Watch Timing Crossover

/-- Logarithm of the number of nats one needs in the matrix,
not just in its eigenvalues. -/
def digits (M : Mat) := log (log (1 / radius M))

variable {z : ℝ} {J : ℕ → ℕ} {u : ℕ → ℝ} {M : ℕ → Mat}

theorem Price.clock (h : Price atTop b.o u M) (hw : Tail b.o C)
    (e : Chain b z J C) (hu : ∀ᶠ i in atTop, u i ∈ Duration.slot b (J i))
    {K : ℝ} (hk : 0 ≤ K) (hc : Calm K z) :
    ∀ᶠ i in atTop, |digits (M i)-time z i| ≤
      (2*Duration.overhead (b.T 0) C (5+16*|C|) K 0 + 6)*log (Crossover.size i) := by
  have hh := hu.mono fun i hi => (b.starts _).trans hi.1
  filter_upwards [h.bounds hw hh,hh,hu] with i hi ht he
  have hg := Duration.at_event hw ht hk hc (by positivity) hi.2 0 i (Duration.energy e he)
  have hf : 1 ≤ -log (radius (M i)) := by linarith [hi.1,(hw.large _ ht).1]
  rwa [digits,one_div,log_inv,← max_eq_right hf,← zero_add (-log _)]

theorem Price.entropy (h : Price atTop b.o u M) (hw : Tail b.o C) (e : Chain b z J C)
    (hu : ∀ᶠ i in atTop, u i ∈ Duration.slot b (J i))
    {S : Set ℝ} (hr : Watch.Regular S) (hz : z ∈ S) :
    Tendsto (fun i => digits (M i)/i) atTop (𝓝 Entropy.h) := by
  obtain ⟨K,hk,hc⟩ := hr.increment
  exact Timing.limit (Z := fun _ => z) (N := id) (A := fun i => digits (M i))
    hr (.of_forall fun _ => hz) tendsto_id (h.clock hw e hu hk (hc z hz))

end
end Tidal.Precision
