import Tidal.Summits.Time

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Summits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}
open Sharp Passage
variable {ι : Type} {s : Scale ι} {b f g l r : ι → ℝ} {x y : s.K}

open Duration
variable {J : ℕ → ℕ} {p : ℝ} {B : Set ℝ} {rep : ℕ → ℝ} {F : ℝ → ℝ}

theorem parametric (ha : Tail a.o C) (hc : Timing.Chain a p J C) (hx : Generic.Standard p)
    (hF : ∀ t ≥ a.o.a, HasDerivAt F (lapse a.o t θ) t)
    (hr : ∀ i, rep i ∈ arc a i) (hτ : 0 < τ) :
    Polarity.Clocked a rep (fun t => log (log (τ/remaining F t))) := by
  apply ((normal_gauge ha hF).law hc ha hx (Polarity.schedule hc hr) (log τ)).congr
  filter_upwards [eventually_ge_atTop a.o.a] with t ht
  rw [log_div hτ.ne' ((lower_pos ht).trans_le (normal_bounds ha hF ht).1).ne',sub_eq_add_neg]

theorem proper (ha : Tail a.o C) (hc : Timing.Chain a p J C) (hx : Generic.Standard p)
    (hz : a.o.a = 0) (θ : ℝ) (hr : ∀ i, rep i ∈ arc a i) (hτ : 0 < τ) :
    Polarity.Clocked a rep (fun t =>
      log (log (τ/left a.o (fun _ => θ) (fun _ => Rest.still) t))) := by
  apply parametric ha hc hx (θ := θ) _ hr hτ
  intro t ht
  have hd := (Rest.normal_clock hz θ).deriv t (hz.ge.trans ht)
  simpa only [Particle.rate,Rest.still,div_one] using! hd

theorem clocks (ha : Controlled a C) (hc : Timing.Chain a p J C) (hx : Generic.Standard p)
    (hz : a.o.a = 0) (hτ : 0 < τ) (hθ : sin θ ≠ 0) (c : Bool)
    (hu : 1 ≤ u) (hv : u ≤ v) (hl : Ioo u v ⊆ B) (hh : B ⊆ Icc u v) :
    let E := events c a.o θ B
    let d := 6*(log v-log u)/π^2
    Latitude.Frequency E (fun t => log (a.o.T t)) d ∧
      Latitude.Frequency E (fun t =>
        log (log (τ/left a.o (fun _ => θ) (fun _ => Rest.still) t))) d := by
  have hf := fun {A : ℝ → ℝ} => rate (A := A) ha hθ c hu hv hl hh
  exact ⟨hf (Polarity.area hc ha.tail hx (inside a θ)),
    hf (proper ha.tail hc hx hz θ (inside a θ) hτ)⟩

end
end Tidal.Summits
