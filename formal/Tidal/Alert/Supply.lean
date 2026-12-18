import Tidal.Alert.Search
import Tidal.Alert.Tradeoff

open Set Filter Topology Real
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy Crossover
open Echo (splitAt)

/-- The same constant works for every precision in the allowed range,
on the original density-one set of steps. -/
structure Supply (A C d B η x K : ℝ) (Y : ℝ → ℝ) (D : Set ℝ) : Prop where
  positive : 1 ≤ K
  regular : ∃ S, Watch.Regular S ∧ x ∈ S
  late : Tendsto m (𝓝[D] 0) atTop
  lifetime : Tendsto (fun ε => gap x (Y ε)/(m ε/h)) (𝓝[D] 0) (𝓝 1)
  bands : ∀ᶠ ε in 𝓝[D] 0, ∀ M ∈ Icc (32*K*log (m ε)) (m ε),
    Band A C d B η x (Y ε) ε M K

variable {A C d B η x K : ℝ} {Y : ℝ → ℝ} {D : Set ℝ}
  {M : ℝ → ℝ} {a : ℝ → ℕ}

theorem Supply.polynomial (h : Supply A C d B η x K Y D) :
    ∀ᶠ ε in 𝓝[D] 0, Band A C d B η x (Y ε) ε (32*K*log (m ε)) K ∧
      exp (-(32*K*log (m ε))) = (m ε)^(-(32*K)) := by
  filter_upwards [h.bands,h.late.eventually (Selection.log_dominated 1 (32*K)),
    h.late.eventually (eventually_gt_atTop 0)] with ε hb he hm
  rw [pow_one] at he
  exact ⟨hb _ ⟨le_rfl,he⟩,by rw [rpow_def_of_pos hm,mul_neg,mul_comm]⟩

theorem Supply.rate (s : Supply A C d B η x K Y D)
    (ht : Tendsto M (𝓝[D] 0) atTop)
    (he : Tendsto (fun ε => log (m ε)/M ε) (𝓝[D] 0) (𝓝 0))
    (hm : ∀ᶠ ε in 𝓝[D] 0, M ε ≤ m ε)
    (ha : ∀ᶠ ε in 𝓝[D] 0,
      a ε ∈ Icc (lower x (m ε) (M ε) K) (upper x (m ε) (M ε) K)) :
    Tendsto (fun ε => (gap x (Y ε)-a ε:ℝ)/M ε) (𝓝[D] 0) (𝓝 (1/h)) ∧
    Tendsto (fun ε => (splitAt x (Y ε)-a ε:ℝ)/M ε) (𝓝[D] 0) (𝓝 (1/h)) := by
  have hl : ∀ᶠ ε in 𝓝[D] 0, Lead x (m ε) (M ε) K (gap x (Y ε)) (a ε) ∧
      Lead x (m ε) (M ε) K (splitAt x (Y ε)) (a ε) := by
    filter_upwards [s.bands,ha,hm,ht.eventually (eventually_gt_atTop 0),
      (he.const_mul (32*K)).eventually_le_const (by simp : 32*K*0 < 1)] with ε hb hi hu hp hh
    rw [← mul_div_assoc,div_le_iff₀ hp,one_mul] at hh
    exact (hb _ ⟨hh,hu⟩).leads _ hi
  obtain ⟨S,hr,hx⟩ := s.regular
  exact ⟨Lead.rate hr hx s.positive ht he (hl.mono fun _ h => h.1),
    Lead.rate hr hx s.positive ht he (hl.mono fun _ h => h.2)⟩

end
end Tidal.Alert
