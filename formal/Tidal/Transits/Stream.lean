import Tidal.Transits.Peak
import Tidal.Summits.Transfer

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {o : Orbit} {i j : ℕ} {C τ t u v θ z d δ x y : ℝ}
variable {γ ψ : ℝ → ℝ} {b : Bool}

variable {E : Set ℝ} {F D : ℝ → ℝ} {R : ℕ → ℝ} {B : Set ℝ}
  {J : ℕ → ℕ}

structure Stream (a : Train) (R : ℕ → ℝ) (E : Set ℝ) (F : ℝ → ℝ) : Prop where
  inside : ∀ i, R i ∈ arc a i
  precise : Latitude.Precise a (F ∘ R)
  counts : ∀ᶠ i in atTop, R i < crest a i ∧ ∀ t ∈ arc a i, t ∈ E ↔ t = R i

def samples (E : Set ℝ) (F : ℝ → ℝ) (B : Set ℝ) := E ∩ F ⁻¹' B

theorem summits_stream (ha : Controlled a C) (h : Path a.o γ δ) (b : Bool) :
    Stream a (peak a γ) {t | summits a.o γ t} (peakValue a γ b) := by
  refine ⟨in_arc a γ,precise ha h b,?_⟩
  filter_upwards [peaks ha h] with i hi
  exact ⟨hi.2.1.trans_le (inside _ _ _ _).2,fun t ht => (hi.2.2 t ht).1⟩

namespace Stream
variable (s : Stream a R E F)
include s

theorem lists (B : Set ℝ) :
    Latitude.Lists a R (fun i => (F ∘ R) i ∈ B) (samples E F B) := by
  refine ⟨s.inside,?_⟩
  filter_upwards [s.counts] with i hi
  refine ⟨fun _ => hi.1,fun t ht => ?_⟩
  rw [samples,mem_inter_iff,hi.2 _ ht,mem_preimage,and_comm]
  exact and_congr_left fun he => by rw [he]; rfl

theorem area (hc : Timing.Chain a x J C) (ht : Tail a.o C) (hx : Generic.Standard x)
    (hu : 1 ≤ u) (hv : u ≤ v) (hl : Ioo u v ⊆ B) (hh : B ⊆ Icc u v) :
    Latitude.Frequency (samples E F B) (fun t => log (a.o.T t)) (6*(log v-log u)/π^2) :=
  (s.lists B).frequency (Polarity.area hc ht hx s.inside) fun _ h =>
    h.full s.precise.accurate.faithful hu hv hl hh

theorem normal (hc : Timing.Chain a x J C) (ht : Tail a.o C) (hx : Generic.Standard x)
    (hD : ∀ᶠ t in atTop, HasDerivAt D (lapse a.o t θ) t) (hτ : 0 < τ)
    (hu : 1 ≤ u) (hv : u ≤ v) (hl : Ioo u v ⊆ B) (hh : B ⊆ Icc u v) :
    Latitude.Frequency (samples E F B) (fun t => log (log (τ/Summits.remaining D t)))
      (6*(log v-log u)/π^2) :=
  Summits.transfer (s.area hc ht hx hu hv hl hh) (Summits.normal_limit ht hτ hD)

theorem flight (hc : Timing.Chain a x J C) (ht : Tail a.o C) (hx : Generic.Standard x)
    {V : ℝ → Particle.Velocity} (hg : Particle.Geodesic a.o γ V) (hτ : 0 < τ)
    (hu : 1 ≤ u) (hv : u ≤ v) (hl : Ioo u v ⊆ B) (hh : B ⊆ Icc u v) :
    Latitude.Frequency (samples E F B) (fun t => log (log (τ/Duration.left a.o γ V t)))
      (6*(log v-log u)/π^2) :=
  Summits.transfer (s.area hc ht hx hu hv hl hh) (Summits.flight_limit ht hτ hg)

end Stream

end
end Tidal.Transits
