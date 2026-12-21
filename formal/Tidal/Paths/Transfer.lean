import Tidal.Paths.Upper
import Tidal.Paths.Attainment

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

open Replica
variable {s : Model} {r : Reference} {γ : Route} {u v E : ℝ} {J : Set ℝ}

variable {y z : ℝ} {g : ℝ → ℝ}

variable {p q ρ : ℝ}

theorem Route.Runs.limit_zero (h : γ.Runs s a) (hh : StrictMonoOn (γ.length s a) (Ici a)) :
    Tendsto (γ.remaining s a) atTop (𝓝[>] 0) := by
  obtain ⟨ht,hp⟩ := h.endpoints hh
  have he := (ht.comp h.late).const_sub (limUnder atTop (γ.length s a))
  rw [sub_self] at he
  exact tendsto_nhdsWithin_iff.mpr ⟨he,hp⟩

theorem positive (hf : Tendsto f atTop (𝓝[>] 0)) (hc : 0 < c) :
    ∀ᶠ t in atTop, 0 < Records.proper f c t := by
  filter_upwards [hf.eventually self_mem_nhdsWithin,(tendsto_nhdsWithin_iff.mp hf).1.eventually
    (gt_mem_nhds (show 0 < c / exp 1 by positivity))] with t ht hh
  apply log_pos
  rw [lt_log_iff_exp_lt (div_pos hc ht),lt_div_iff₀ (show 0 < f t from ht),mul_comm]
  exact (lt_div_iff₀ (exp_pos _)).mp hh

theorem change_unit (hf : Tendsto f atTop (𝓝[>] 0)) (hc : 0 < c) (hk : 0 < k) :
    Tendsto (fun t => Records.proper f c t / Records.proper f k t) atTop (𝓝 1) := by
  have hh := (changes hc hf).div (changes hk hf) one_ne_zero
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards [(dial_top.comp hf).eventually (eventually_gt_atTop 0)] with t ht
  exact div_div_div_cancel_right₀ (show 0 < dial (f t) from ht).ne' _ _

theorem rescale (hf : Tendsto f atTop (𝓝[>] 0)) (hc : 0 < c) (hk : 0 < k)
    (h : Tendsto (fun t => log t/Records.proper f c t) atTop (𝓝 ρ))
    {E : Set ℝ} (he : Latitude.Frequency E log d) :
    Latitude.Frequency E (Records.proper f k) (d*ρ) := by
  filter_upwards [he] with t₀ hi
  have hv := (hi.mul h).mul (change_unit hf hc hk)
  rw [mul_one] at hv
  apply hv.congr'
  filter_upwards [positive hf hc,eventually_gt_atTop (1:ℝ)] with t hp ht
  rw [← mul_div_assoc _ (log t),div_mul_cancel₀ _ (log_pos ht).ne',← mul_div_assoc,div_mul_cancel₀ _ hp.ne']

end
end Tidal.Paths
