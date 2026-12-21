import Tidal.Latitude.Physical

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Latitude
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}

variable {J : ℕ → ℕ} {x L : ℝ} {B : Set ℝ} {c : Bool} {A : ℝ → ℝ}

theorem as_events (b c : Bool) (P : ℕ → Prop) :
    Polarity.all (fun i => Polarity.side b i = c ∧ P i) = Polarity.events b c P := by
  ext n
  exact Finset.sum_congr rfl fun i _ => by dsimp; split_ifs <;> rfl

theorem at_time (ha : Controlled a C) (hL : 0 < L) (hθ : Pole c θ)
    (hu : 1 ≤ u) (hv : u ≤ v) (hl : Ioo u v ⊆ B) (hh : B ⊆ Icc u v)
    (hw : Polarity.Clocked a (sample a (fun _ => L)) A) :
    Frequency (measuredAt a θ L B) A (3*(log v-log u)/π^2) := by
  apply (list (L := fun _ => L) a (fun _ => hL) hθ B).frequency hw
  intro N h
  have hp := (measured ha (fun _ => L)).accurate.faithful
  rw [show 3*(log v-log u)/π^2 = Polarity.half v-Polarity.half u by
    unfold Polarity.half; ring]
  unfold position
  simp only [as_events]
  exact h.interval (first a) c hp hu hv hl hh

theorem clocks (ha : Controlled a C) (hc : Timing.Chain a x J C) (hx : Generic.Standard x)
    (hz : a.o.a = 0) (hs : a.o.s 0 = 0) (hτ : 0 < τ) (hL : 0 < L) (hθ : Pole c θ)
    (hu : 1 ≤ u) (hv : u ≤ v) (hl : Ioo u v ⊆ B) (hh : B ⊆ Icc u v) :
    let E := measuredAt a θ L B
    let d := 3*(log v-log u)/π^2
    Frequency E (fun t => log (a.o.T t)) d ∧
      Frequency E (fun t => log (log (τ/Duration.left a.o (fun _ => θ)
        (fun _ => Poles.normal) t))) d := by
  have ht := localizes a (fun _ => L)
  have hf := fun {A : ℝ → ℝ} => at_time (A := A) ha hL hθ hu hv hl hh
  exact ⟨hf (Polarity.area hc ha.tail hx ht),
    hf (Polarity.proper hc ha.tail hx ht (Poles.geodesic hz hθ.1) hs hτ)⟩

end
end Tidal.Latitude
