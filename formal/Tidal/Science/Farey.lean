import Tidal.Science.Resolution

open Set Filter Topology Real
namespace Tidal
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse Spectral Particle
open scoped Classical

namespace Sharp

/-- The same power loss for all the rational thresholds at once.
The product of their two heights is what matters. -/
theorem farey (C : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ K > 0, ∃ A : ℝ, ∀ w : Scan C δ, A ≤ w.a.T (w.j-1) → event w.pose →
      ∀ V : Velocity, V.unit → ∀ m n : ℕ, 0 < m → 0 < n →
      (m:ℝ)*n ≤ exp (2*earlier w-K*log (w.a.T w.j)) →
      let ω := ratio (Boost.rest w.pose (lapse w.a.o w.t w.θ) V)
      SameSide ω (Shadow.q w.a.r w.j) (m/n) ∧
      SameSide w.q (Shadow.q w.a.r w.j) (m/n) := by
  obtain ⟨K,hK,A,h⟩ := uniform C hd
  obtain ⟨B,hB⟩ := eventually_atTop.mp (joint_separation C)
  refine ⟨K+4,by positivity,max A B,fun w hw he V hv m n hm hn hm' => ?_⟩
  obtain ⟨ha,hb⟩ := max_le_iff.mp hw
  have ht := hb.trans (w.a.time_mono.monotone (Nat.sub_le w.j 1))
  have hl := log_nonneg (one_le_two.trans (w.good.late.sizes w.j).1)
  have hq := hB _ ht w.a w.j m n (2*earlier w-K*log (w.a.T w.j)) w.good rfl hm hn
    ((sub_le_self _ (mul_nonneg hK.le hl)).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) two_pos.le))
    (by rw [show 2*earlier w-K*log (w.a.T w.j)-4*log (w.a.T w.j) =
          2*earlier w-(K+4)*log (w.a.T w.j) by ring]; exact hm')
  rw [neg_sub] at hq
  have hr := (h w ha he V hv).trans_lt hq
  have hh := lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _))
    (lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) hr)
  refine ⟨sides ((le_add_of_nonneg_left (abs_nonneg _)).trans_lt hh),sides ?_⟩
  rw [abs_sub_comm _ w.q] at hh
  exact (abs_sub_le _ _ _).trans_lt hh

end Sharp

namespace Letter
variable {A C x : ℝ} {g : Weaver.Metric} {b : Logbook A C x}

theorem Actual.farey (p : Actual g b) :
    ∃ K > 0, ∃ L : ℝ, ∀ j, L ≤ b.a.T (j-1) → ∀ t ∈ arc b.a j, ∀ f : Axes b,
      Outside (f.index g t) → ∀ m n : ℕ, 0 < m → 0 < n →
      (m:ℝ)*n ≤ exp (2*min (b.a.T j) (b.a.o.T t)-K*log (b.a.T j)) →
      SameSide (ratio (f.matrix g t)) (Shadow.q b.a.r j) (m/n) := by
  obtain ⟨K,hK,L,hL⟩ := Sharp.farey C b.clear
  refine ⟨K,hK,L,fun j hj t ht f he m n hm hn hm' => ?_⟩
  have h₀ := b.geodesic.zero.ge.trans (active ht)
  rw [(p.axes f h₀).2.2.1]
  exact (hL (b.scan ht) hj (p.scan_event f ht he) _ (b.geodesic.unit t h₀) _ _ hm hn hm').1

end Letter
end
end Tidal
