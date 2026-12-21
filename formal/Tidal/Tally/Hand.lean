import Tidal.Tally.Common
import Tidal.Tally.Reset

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tally
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Timing Duration
open scoped Classical
variable {o : Orbit} {a : Train} {γ : ℝ → ℝ} {v : ℝ → Velocity}
    {C x τ δ K M t θ z : ℝ} {J : ℕ → ℕ} {w : Schedule a J} {i k : ℕ}

open BianchiIX Entropy Crossover Watch
variable {S : Set ℝ} {ε D y : ℝ} {n : ℕ}

/-- Both the timestamp and the lengths in the recursion refer to
physical events. The choice of the timestamp within a sweep is free. -/
def Reports (γ : ℝ → ℝ) (w : Schedule a J) (R : ℝ → ℝ) (τ : ℝ) : Prop :=
  ∀ k : ℕ, ∃ D ≥ 0, ∀ᶠ n in atTop, ∀ t ∈ arc a (J (k+n)),
    |log (log (τ/R t))-clock (fun j => length γ w (k+j)) n| ≤ D*log (size n)

variable (p : Cutoff.Track a γ C δ) (e : Chain a x J C) (r : Record a J γ w)
include p e r

variable (g : Generic.Standard x)
include g

theorem report {R : ℝ → ℝ} (hτ : 0 < τ) (hf : Polarity.Gauge a (fun t => -log (R t)) K)
    (hr : ∀ t ≥ a.o.a, 0 < R t) : Reports γ w R τ := by
  intro k
  obtain ⟨D,hd,hD⟩ := restarted e g p.tail hf.positive (log τ) k
  refine ⟨D,hd,?_⟩
  filter_upwards [hD] with n hn t ht
  rw [log_div hτ.ne' (hr t (active ht)).ne',sub_eq_add_neg,funext (digit p e r)]
  exact hn _ (arc_slot ht) _ (hf.range _ (active ht))

theorem free (hv : Geodesic a.o γ v) (hτ : 0 < τ) :
    Reports γ w (left a.o γ v) τ := by
  have hh := (a.chain 0).left
  rw [p.launch,hv.zero] at hh
  exact report p e r g hτ (Polarity.proper_gauge p.tail hv hh)
    (fun t ht => ((finishes p.tail hv).2 _ (hv.zero.ge.trans ht)).1)

theorem stationary (hz : a.o.a = 0) (θ : ℝ) (hτ : 0 < τ) :
    Reports γ w (left a.o (fun _ => θ) (fun _ => Rest.still)) τ := by
  let F := Particle.proper a.o (fun _ => θ) (fun _ => Rest.still)
  have hf : ∀ t ≥ a.o.a, HasDerivAt F (lapse a.o t θ) t := by
    intro t ht
    have hd := (Rest.normal_clock hz θ).deriv t (hz.ge.trans ht)
    simpa only [Particle.rate,Rest.still,div_one,F] using! hd
  exact report p e r g hτ (Summits.normal_gauge p.tail hf)
    (fun t ht => (lower_pos ht).trans_le (Summits.normal_bounds p.tail hf ht).1)

omit g in
theorem reverse {P : ℝ → ℝ → Prop} (hh : Law x γ w sL P) (k : ℕ) (he : 0 < ε) :
    let N := fun L => endings a γ (P L)-k
    let d := fun j => length γ w (k+j)
    (∃ D ≥ 0, ∀ᶠ L in atTop, ∀ i : ℕ, ∃ ξ, |ξ-h| ≤ ε ∧
      |sL L-clock d i-ξ*((N L:ℝ)-i)| ≤ D*log (size i)) ∧
    ∃ D ≥ 0, ∀ᶠ i in atTop, |(N (exp ((pair d i).1^2)):ℝ)-i| ≤ D*log (size i) :=
  ⟨rebased e.point (funext (digit p e r)) hh.2 Timing.scale_top k he,
    level e.point (funext (digit p e r)) hh.2 k⟩

end
end Tidal.Tally
