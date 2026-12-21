import Tidal.Paths.Units
import Tidal.Paths.Upper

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

theorem scale (hf : Tendsto f atTop (𝓝[>] 0)) (hp : 1 ≤ p) (hq : 0 ≤ q)
    (hg : g =ᶠ[atTop] retarded p q ∘ f)
    (hr : Tendsto (fun z => z/stretch p q z) atTop (𝓝 ρ)) (hc : 0 < c) :
    Tendsto (fun t => Records.proper f 1 t/Records.proper g c t) atTop (𝓝 ρ) := by
  have hh := ((shrinks hp hq).comp hf).congr' hg.symm
  have hx := hr.comp (dial_top.comp hf)
  have hm := hx.div (changes hc hh) one_ne_zero
  rw [div_one] at hm
  apply hm.congr'
  filter_upwards [hg,(dial_top.comp hh).eventually (eventually_gt_atTop 0)] with t ht h₁
  have hz : 0 < dial (g t) := h₁
  change dial (f t)/stretch p q (dial (f t))/(Records.proper g c t/dial (g t)) = _
  rw [← dial_eq,← show g t = retarded p q (f t) from ht,
    div_div_div_cancel_right₀ hz.ne']
  unfold Records.proper
  rw [one_div,log_inv]
  rfl

theorem fraction {A : Set ℝ} (hf : Tendsto f atTop (𝓝[>] 0)) (hp : 1 ≤ p) (hq : 0 ≤ q)
    (hg : g =ᶠ[atTop] retarded p q ∘ f)
    (hr : Tendsto (fun z => z/stretch p q z) atTop (𝓝 ρ)) (hc : 0 < c)
    (he : Latitude.Frequency A (Records.proper f 1) d) :
    Latitude.Frequency A (Records.proper g c) (d*ρ) := by
  filter_upwards [he] with t₀ hi
  apply (hi.mul (scale hf hp hq hg hr hc)).congr'
  filter_upwards [(dial_top.comp hf).eventually (eventually_gt_atTop 0)] with t ht
  have hn : 0 < Records.proper f 1 t := by
    rw [Records.proper,one_div,log_inv]
    exact ht
  rw [← mul_div_assoc,div_mul_cancel₀ _ hn.ne']

end
end Tidal.Paths
