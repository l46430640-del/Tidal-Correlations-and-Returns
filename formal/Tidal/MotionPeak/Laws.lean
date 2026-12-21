import Tidal.MotionPeak.Sequence
import Tidal.Images.Triples
import Tidal.Chronicles.Frequency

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

theorem area (e : Origin o C d a x J) (g : Geodesic o γ u) (p : Transits.Path o γ δ) (b : Bool) :
    Chronicles.Rates (events b o γ u) (value o γ u) (fun s => log (o.T s)) := by
  intro r y hr hy B hl hh
  apply restart _ e.clock
  have L := all e g p b B
  exact L.frequency (Polarity.area e.chain e.control.tail e.typical L.inside)
    fun _ h => h.full (faithful e g p).faithful hr hy hl hh

theorem ordered (e : Origin o C d a x J) (g : Geodesic o γ u) (p : Transits.Path o γ δ)
    (h : Latitude.Lists a (dates a d γ) (fun i => i ∈ range J) (since d E)) :
    ∀ᶠ t in atTop, ∃ R : ℕ → ℝ, Ordered (E ∩ Ici t) R ∧
      Transits.Gauss (fun n => value o γ u (R n)-1) := by
  have hh := Transits.blocks e.typical (Transits.follows e.chain (faithful e g p))
  filter_upwards [Chronicles.ordered h e.chain.increasing] with t ht
  exact ⟨_,ht,drop hh (Timing.index (Chronicles.dates (dates a d γ) J d) t)⟩

def retained (b : Bool) (o : Orbit) (γ : ℝ → ℝ) (u : ℝ → Velocity) :=
  Transits.samples (events b o γ u) (quotient o γ u) (Iio (3/10))

/-- Physical event times, for either orbit length or projected Jacobi
separation, counted from the original launch. -/
theorem laws (h : Survey o C) (g : Geodesic o γ u)
    (hd : 0 < δ) (ha : ∀ᶠ t in atTop, δ ≤ |sin (γ t)|) (hτ : 0 < τ) (b : Bool) :
    Chronicles.Rates (events b o γ u) (value o γ u) (fun t => log (o.T t)) ∧
    Chronicles.Rates (events b o γ u) (value o γ u)
      (fun t => log (log (τ/Duration.left o γ u t))) ∧
    GaussRecord (events b o γ u) (value o γ u) ∧
    ∀ᶠ t in atTop, ∃ R : ℕ → ℝ, Ordered (retained b o γ u ∩ Ici t) R ∧
      Transits.Gauss (fun n => value o γ u (R n)-1) := by
  obtain ⟨_,_,_,_,_,e⟩ := origin h 0
  have p := Transits.path (o := o) hd ha ((eventually_ge_atTop 0).mono fun _ => angular g)
  obtain ⟨hq,hr⟩ := kept e g p b
  have hs := area e g p b
  exact ⟨hs,fun l r hl hr B hu hv =>
    Summits.transfer (hs l r hl hr B hu hv) (e.flight g hτ),ordered e g p hq,ordered e g p hr⟩

theorem image (e : Origin o C d a x J) (g : Geodesic o γ u) (p : Transits.Path o γ δ)
    {l r : ℝ} (hl : 1 ≤ l) (hr : l < r) (hB : Images.Bin l r B)
    {G : Images.Triple → ℝ} (hG : Continuous G) :
    Tendsto (Images.mean (record a d o γ u) B (G ∘ Images.triple a (shift d γ))) atTop
      (𝓝 ((∫ y in l..r, G (Images.curve y)/y)/(log r-log l))) :=
  Images.law e.chain e.control e.typical (journey e.later p)
    (faithful e g p) hl hr hB hG

end
end Tidal.MotionPeak
