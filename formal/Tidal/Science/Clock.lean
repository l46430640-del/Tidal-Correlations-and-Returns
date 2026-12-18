import Tidal.Science.Horizon

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! The proper-time remainder is uniform, even if the launch
positions and directions vary with the amplitude. Only the
initial Lorentz factor needs a common upper bound. -/

open Timing Duration

variable {A C x y z τ ε L : ℝ} {D : Set ℝ} {Y : ℝ → ℝ} {M g : ℝ}

def error (A C K M c : ℝ) := 2*overhead A C K M (log c)+6

theorem error_pos {K : ℝ} (hk : 0 < K) (A C M τ : ℝ) : 0 < error A C K M τ := by
  have := overhead_pos A C M (log τ) hk
  unfold error
  positivity

namespace Logbook
variable (b : Logbook A C x)

def proper (τ : ℝ) := b.w.watch b.track.tail b.geodesic τ
def curvature (τ : ℝ) := b.track.stream b.w τ

theorem proper_close (τ : ℝ) (hm : 0 ≤ M) (hx : Watch.Calm M x) (hg : b.start.G ≤ g) :
    Close (error A C (B C g) M τ) x (b.proper τ).era := by
  have hh := b.w.watch_close b.track.tail b.geodesic τ b.zero b.chain hm hx hg
  rwa [b.initial] at hh

theorem curvature_close (τ : ℝ) (hm : 0 ≤ M) (hx : Watch.Calm M x) :
    Close (error A C (Cutoff.coefficient C) M τ) x (b.curvature τ).era := by
  have hh := b.track.close b.w τ b.chain hm hx
  rwa [b.initial] at hh

theorem exact_time (hτ : 0 < τ) (i : ℕ) (hi : 0 < (b.proper τ).era i) :
    b.clock τ i = (b.proper τ).era i :=
  (b.w.exact_reading b.track.tail b.geodesic hτ hi).symm

end Logbook

namespace Law
variable (p : Law x Y D)
include p

theorem size_first :
    ∀ᶠ ε in 𝓝[D] 0, log (size (gap x (Y ε))) ≤ 2*log (m ε) := by
  have hle := nhdsWithin_mono 0 p.positive
  filter_upwards [p.toTrack.lifetime.eventually_le_const (show (1:ℝ) < 2 by norm_num),
    m_top.eventually (eventually_ge_atTop (2/h+1)) |>.filter_mono hle,
    m_top.eventually (eventually_ge_atTop 2) |>.filter_mono hle] with ε hr hu hm
  have hp : 0 < m ε := by linarith
  rw [horizon,div_le_iff₀ (div_pos hp hpos),← mul_div_assoc,← div_mul_eq_mul_div] at hr
  have h1 : size (gap x (Y ε)) ≤ (m ε)^2 := by unfold size; nlinarith
  simpa only [log_pow,Nat.cast_ofNat] using log_le_log (size_pos _) h1

theorem dials (A C τ : ℝ) (hg : 0 < g) :
    ∃ K > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ z ∈ ({x,Y ε} : Set ℝ), ∀ b : Logbook A C z,
      b.start.G ≤ g → let t := (b.proper τ).era (gap x (Y ε))
        0 < t ∧ |t-m ε| ≤ K*log (m ε) := by
  obtain ⟨S,hr,hx,hy⟩ := p.control
  obtain ⟨M,hm,hc⟩ := hr.increment
  obtain ⟨K,hK,hf⟩ := p.first_time
  let E := error A C (B C g) M τ
  have hE : 0 < E := error_pos (by unfold B; positivity) A C M τ
  have hle := nhdsWithin_mono 0 p.positive
  refine ⟨K+2*E,by positivity,?_⟩
  filter_upwards [hf,p.size_first,self_mem_nhdsWithin,
    m_top.eventually (eventually_gt_atTop 0) |>.filter_mono hle,
    m_top.eventually (Selection.log_dominated 1 (2*(K+2*E))) |>.filter_mono hle]
      with ε he hs hε hp hq z hz b hb
  have hu : z ∈ S := by
    rcases mem_insert_iff.mp hz with rfl | hl
    · exact hx
    rw [mem_singleton_iff.mp hl]
    exact hy ε hε
  let i := gap x (Y ε)
  have hh : |(b.proper τ).era i-m ε| ≤ (K+2*E)*log (m ε) := by
    refine (abs_sub_le _ (Watch.time z i) _).trans ?_
    have ht : |(b.proper τ).era i-Watch.time z i| ≤ E*log (size i) :=
      b.proper_close τ hm (hc _ hu) hb i
    change log (size i) ≤ _ at hs
    linarith only [ht,he z hz,mul_le_mul_of_nonneg_left hs hE.le]
  rw [pow_one] at hq
  have hh' : 0 < (b.proper τ).era i := by linarith only [(abs_le.mp hh).1,hq,hp]
  exact ⟨hh',hh⟩

theorem clocks (A C : ℝ) (hg : 0 < g) (hτ : 0 < τ) :
    ∃ K > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ z ∈ ({x,Y ε} : Set ℝ), ∀ b : Logbook A C z,
      b.start.G ≤ g → |b.clock τ (gap x (Y ε))-m ε| ≤ K*log (m ε) := by
  obtain ⟨K,hK,he⟩ := p.dials A C τ hg
  refine ⟨K,hK,?_⟩
  filter_upwards [he] with ε hh z hz b hb
  obtain ⟨hi,hl⟩ := hh z hz b hb
  rwa [b.exact_time hτ _ hi]

end Law

end
end Tidal.Letter
