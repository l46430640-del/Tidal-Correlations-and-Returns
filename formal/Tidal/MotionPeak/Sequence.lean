import Tidal.MotionPeak.Observed

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

variable {o : Orbit} {γ : ℝ → ℝ} {u : ℝ → Velocity} {a : Train} {i : ℕ}
    {t v d C δ θ : ℝ}

open Generic Chronicles
variable {x y τ : ℝ} {J : ℕ → ℕ} {b : Bool} {E B : Set ℝ}
  {F : ℝ → ℝ} {R : ℕ → ℝ}

def record (a : Train) (d : ℝ) (o : Orbit) (γ : ℝ → ℝ) (u : ℝ → Velocity) (i : ℕ) :=
  value o γ u (dates a d γ i+d)

theorem calibrated (e : Origin o C d a x J) (g : Geodesic o γ u) (p : Transits.Path o γ δ)
    {β : ℝ} (hb : β < 1) :
    ∀ᶠ i in atTop, |record a d o γ u i-Shadow.q a.r i| ≤ exp (-(β*a.T i)) ∧
      (quotient o γ u (dates a d γ i+d) < 3/10 ↔ record a d o γ u i < 2) ∧
      (quotient o γ u (dates a d γ i+d) < 1/(9*√2) ↔ record a d o γ u i^2 < 2) := by
  filter_upwards [walks e g p,accurate e.control hb] with i hi hh
  have he := hh _ _ _ hi.summit
  have hs : 0 ≤ dates a d γ i := e.later.start.ge.trans (active (inside ..))
  rw [record,value,readout e.later g hs,dates,max_eq_right he.1.le]
  exact ⟨he.2.2.1,thresholds he.1⟩

theorem faithful (e : Origin o C d a x J) (g : Geodesic o γ u) (p : Transits.Path o γ δ) :
    Latitude.Accurate a (record a d o γ u) :=
  ⟨1/2,by norm_num,(calibrated e g p (by norm_num : (1:ℝ)/2 < 1)).mono fun _ hi => hi.1⟩

theorem all (e : Origin o C d a x J) (g : Geodesic o γ u) (p : Transits.Path o γ δ)
    (b : Bool) (B : Set ℝ) :
    Latitude.Lists a (dates a d γ) (fun i => record a d o γ u i ∈ B)
      (since d (Transits.samples (events b o γ u) (value o γ u) B)) := by
  refine ⟨inside a (Generic.shift d γ),?_⟩
  filter_upwards [enumerates e g p b] with i hi
  refine ⟨fun _ => hi.1,fun t ht => ?_⟩
  rw [since,mem_ofPred_eq,Transits.samples,mem_inter_iff,mem_preimage,hi.2 t ht,and_comm]
  exact and_congr_left fun h => by rw [h]; rfl

theorem kept (e : Origin o C d a x J) (g : Geodesic o γ u) (p : Transits.Path o γ δ)
    (b : Bool) :
    Latitude.Lists a (dates a d γ) (fun i => i ∈ range J)
      (since d (Transits.samples (events b o γ u) (value o γ u) (Iio 2))) ∧
    Latitude.Lists a (dates a d γ) (fun i => i ∈ range J)
      (since d (Transits.samples (events b o γ u) (quotient o γ u) (Iio (3/10)))) := by
  have he := Transits.selected e.chain e.control (faithful e g p)
  have ha := (all e g p b (Iio 2)).enumerates
  have hq := (enumerates e g p b).and (calibrated e g p (by norm_num : (1:ℝ)/2 < 1))
  constructor
  · refine ⟨inside a (Generic.shift d γ),?_⟩
    filter_upwards [he,ha] with i hi hv
    exact ⟨fun h => hv.1 (hi.1.mpr h),fun t ht => (hv.2 t ht).trans (and_congr_left' hi.1)⟩
  refine ⟨inside a (Generic.shift d γ),?_⟩
  filter_upwards [he,hq] with i hi hv
  refine ⟨fun _ => hv.1.1,fun t ht => ?_⟩
  rw [since,mem_ofPred_eq,Transits.samples,mem_inter_iff,mem_preimage,mem_Iio,hv.1.2 t ht,and_comm]
  exact and_congr_left fun h => by rw [h]; exact hv.2.2.1.trans hi.1

end
end Tidal.MotionPeak
