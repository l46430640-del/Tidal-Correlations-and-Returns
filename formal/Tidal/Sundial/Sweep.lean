import Tidal.Sundial.Balance
import Tidal.MotionPeak.Observed
import Tidal.Ranging.Curves

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Sundial
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Flux
open scoped Classical Filter
variable {o : Orbit} {a : Train} {γ ψ : ℝ → ℝ} {v : ℝ → Velocity}
  {x C L B K δ t u c : ℝ} {i k : ℕ} {J : ℕ → ℕ}

open Residue Optics
variable {ι : Type} {j : ι → ℕ} {τ : ι → ℝ} {l : Filter ι}

def Match (a : Train) (γ : ℝ → ℝ) (v : ℝ → Velocity) (d t : ℝ) :=
  |balance (matrix a.o γ v t)-1| ≤ exp (-(d*Xi (a.o.T t)))

theorem entire (a : Train) (C : ℝ) (hv : Geodesic a.o γ v)
    (hm : moving a.o c (γ 0) (v 0)) :
    ∃ d > 0, ∀ᶠ i in atTop, ∀ t, Window a i t C → Match a γ v d t := by
  let U := {p : ℕ × ℝ | Window a p.1 p.2 C}
  let l := comap Prod.fst atTop ⊓ 𝓟 U
  have ht : Tendsto Prod.fst l atTop := tendsto_comap.mono_left inf_le_left
  have hw : ∀ᶠ p in l, Window a p.1 p.2 C := eventually_inf_principal.mpr (.of_forall fun _ h => h)
  obtain ⟨d,hd,he⟩ := balance_time (j := Prod.fst) (τ := Prod.snd) (a.diverges.comp ht) hw hv hm
  change ∀ᶠ p in (comap Prod.fst atTop ⊓ 𝓟 U), Match a γ v d (Prod.snd p) at he
  rw [eventually_inf_principal,eventually_comap] at he
  exact ⟨d,hd,he.mono fun i hi t ht => hi (i,t) rfl ht⟩

theorem central (ha : Controlled a C) :
    ∀ᶠ i in atTop, ∀ t ∈ arc a i, |a.o.s t| ≤ log (a.T i)^2 → Window a i t C := by
  have hp : Tendsto (prev (fun _ => a) id) atTop atTop := a.diverges.comp (tendsto_sub_atTop_nat 1)
  filter_upwards [tiny_drift (.of_forall fun _ => ha) hp,
    hp.eventually (Selection.log_dominated 2 36),eventually_gt_atTop 0] with i hi he hn t ht hs
  obtain ⟨h₁,h₂,h₃,_⟩ := ha.late.sizes (i-1)
  have hl := ha.late.time_upper (i-1) h₁ h₂ (a.tall (by linarith) (ha.late.speed _) h₃).1
  rw [Nat.sub_add_cancel hn] at hl
  have hb := log_le_log (zero_lt_two.trans_le (ha.late.sizes i).1) hl
  rw [log_pow,Nat.cast_ofNat] at hb
  have hh := pow_le_pow_left₀ (log_nonneg (one_le_two.trans (ha.late.sizes i).1)) hb 2
  change 36*log (a.T (i-1))^2 ≤ a.T (i-1) at he
  exact ⟨ha,ht,hs,by linarith only [hs,hh,he],hi⟩

theorem power (ha : Controlled a C) (hv : Geodesic a.o γ v)
    (hm : moving a.o c (γ 0) (v 0)) :
    ∃ d > 0,
      (∀ᶠ i in atTop, ∀ t ∈ arc a i, |a.o.s t| ≤ log (a.T i)^2 → Match a γ v d t) ∧
      ∀ {δ : ℝ}, Transits.Path a.o γ δ → ∀ᶠ i in atTop,
        Match a γ v d (MotionPeak.peak a γ i) ∧
        ∀ t, Ranging.observed a γ i t → Match a γ v d t := by
  obtain ⟨d,hd,h⟩ := entire a C hv hm
  refine ⟨d,hd,?_,fun {δ} hp => ?_⟩
  · filter_upwards [h,central ha] with i hi he t ht hs using hi t (he t ht hs)
  filter_upwards [h,MotionPeak.late ha 96 hp.margin,Transits.tail a hp.away,Ranging.windows ha hp]
    with i hi he hs hr
  have hw := MotionPeak.fall he hs hv
  exact ⟨hi _ hw.summit.toWindow,fun t ht => hi t (hr t ht)⟩

end
end Tidal.Sundial
