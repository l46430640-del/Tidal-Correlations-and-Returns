import Tidal.Belt.Power
import Tidal.Sundial.Fixed

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Belt
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Flux Residue Optics
open scoped Classical Filter
variable {a : Train} {γ : ℝ → ℝ} {v : ℝ → Velocity} {t u C κ c : ℝ} {i : ℕ}

variable {o : Orbit} {δ d A x : ℝ} {b : Letter.Logbook A C x}

theorem passages (ha : Controlled a C) (hv : Geodesic a.o γ v)
    (hm : moving a.o c (γ 0) (v 0)) (hp : Transits.Path a.o γ δ) (κ : ℝ) :
    ∀ᶠ i in atTop, ∀ t, t = MotionPeak.peak a γ i ∨ Ranging.observed a γ i t →
      |balance (matrix a.o γ v t)-1| ≤ error (a.o.T t+κ) := by
  filter_upwards [power ha hv hm κ,covers ha κ,MotionPeak.late ha 96 hp.margin,
    Transits.tail a hp.away,Ranging.windows ha hp] with i hi hu he hs hr t ht
  have hw : Window a i t C := by
    rcases ht with rfl|h
    · exact (MotionPeak.fall he hs hv).summit.toWindow
    exact hr t h
  exact hi t hw.arc (hw.close.trans ((le_max_left ..).trans hu))

def exactPower (o : Orbit) (γ : ℝ → ℝ) (v : ℝ → Velocity) (κ t : ℝ) :=
  |balance (matrix o γ v t)-1| ≤ error (o.T t+κ)

def Records (o : Orbit) (γ : ℝ → ℝ) (v : ℝ → Velocity) (b : Letter.Logbook A C x) (d κ : ℝ) :=
  (∀ᶠ i in atTop, exactPower o γ v κ (MotionPeak.peak b.a b.θ i+d) ∧
      exactPower o γ v κ (b.w.hit i+d) ∧
      ∀ t ∈ arc b.a i, |b.a.o.s t| ≤ radius b.a i κ → exactPower o γ v κ (t+d)) ∧
    ∀ᶠ i in atTop, ∀ t ∈ Icc (b.w.hit (b.j i)) (b.w.bit i), exactPower o γ v κ (t+d)

theorem measured (e : Generic.Excerpt o γ v d b)
    (hm : moving b.a.o c (b.θ 0) b.start) (κ : ℝ) : Records o γ v b d κ := by
  have h := Forecast.path b.track b.clear
  have hh := power b.track.toControlled b.geodesic hm κ
  have hr := passages b.track.toControlled b.geodesic hm h κ
  have eq (t : ℝ) (ht : b.a.o.a ≤ t)
      (hp : |balance (matrix b.a.o b.θ b.v t)-1| ≤ error (b.a.o.T t+κ)) :
      exactPower o γ v κ (t+d) := by
    have hs := b.geodesic.zero.ge.trans ht
    have hx : b.a.o.T t = o.T (t+d) := congrFun (e.starts.translate hs) 0
    have he : matrix b.a.o b.θ b.v t = matrix o γ v (t+d) := e.matrix hs
    rwa [exactPower,← he,← hx]
  constructor
  · filter_upwards [hh,hr,Transits.spans h b.track.toControlled] with i hi hu hs
    have h₁ := hu _ (.inr (.inl rfl))
    rw [(b.record.hits _ _ hs.negative).2] at h₁
    exact ⟨eq _ (active (MotionPeak.inside ..)) (hu _ (.inl rfl)),
      eq _ (active (b.record.hitArc i)) h₁,fun t ht hx => eq _ (active ht) (hi t ht hx)⟩
  filter_upwards [Forecast.sites b.track b.chain b.record b.clear,
    b.chain.increasing.tendsto_atTop.eventually hr] with i hi hu t ht
  rw [← hi.1] at ht
  exact eq _ (active (Transits.holds ht)) (hu t (.inr (.inr ⟨b.chain.right i,ht⟩)))

end
end Tidal.Belt
