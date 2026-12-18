import Tidal.Sensor.Uniform
import Tidal.Scan.Clock
import Tidal.Dial.Orientation

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical Matrix

namespace Sensor
open BianchiIX

variable {A C d D K x : ℝ} {g : Weaver.Metric}
  {b : Logbook A C x} {m n : ℕ}

def epoch (b : Logbook A C x) (τ : ℝ) := b.a.o.T (b.parameter τ)

def Clear (d : ℝ) (b : Logbook A C x) := ∀ t ≥ 0, d ≤ |sin (b.θ t)|

def Accurate (K D : ℝ) (m n : ℕ) (b : Logbook A C x) (g : Weaver.Metric) : Prop :=
  ∀ i ≥ m, ∀ τ ∈ b.windowAt i, ∀ (f : Axes b) (N : Mat),
    b.start.G^2*Optics.weight (f.weyl g τ-N) ≤ exp (2*epoch b τ-K*log (epoch b τ)) →
    ∀ y, |y-(Dial.q N-1)| ≤ exp (-(K*log (epoch b τ))) →
      Decodes b i n y ∧ |y-gaussMap^[i] x| ≤ exp (-(D*log (epoch b τ))) ∧
      |Dial.q N-1-gaussMap^[i] x| ≤ exp (K*log (epoch b τ)-2*epoch b τ)*
        max 1 (b.start.G^2*Optics.weight (f.weyl g τ-N))

/-- A common starting index and exponent, before either the spacetime
or the observer is selected. -/
theorem accurate (A C : ℝ) (hd : 0 < d) (hD : 0 < D) (n : ℕ) :
    ∃ K > 0, ∃ m, ∀ {x} {b : Logbook A C x} {g : Weaver.Metric}, Clear d b → Actual g b →
      Accurate K D m n b g := by
  obtain ⟨K,hK,m,h⟩ := powers A C hd hD n
  refine ⟨K,hK,m,?_⟩
  intro x b g hc p i hi τ ht f N he y hy
  obtain ⟨hf,_⟩ := b.between ht
  have h₀ := b.dated hf
  have ho := f.ortho _ h₀
  have hv := b.geodesic.unit _ h₀
  obtain ⟨U,hu,hq,_⟩ := Dial.back (e := f.e (b.parameter τ)) (Gauge.rotation ho hv (f.time _ h₀))
    (b.tide (b.parameter τ)) N
  unfold Precision.reframe at hu
  rw [Axes.weyl,Axes.matrix,Gauge.rest_change _ _ ho hv,p.measurement _ h₀,← hu] at he ⊢
  rw [hq] at hy ⊢
  let w : Shot A C d := ⟨x,b,i,b.parameter τ,U,hf,hc⟩
  have hr : (b.a.o.R (b.parameter τ))^2 = exp (-2*epoch b τ) := by
    have ht' := b.a.o.rpos (b.geodesic.zero.le.trans h₀)
    rw [epoch,Orbit.T,neg_mul_neg,two_mul,exp_add,exp_log ht',sq]
  let Δ := b.start.G^2*Optics.weight (b.tide (b.parameter τ)-U)
  have hd : w.error = exp (-2*epoch b τ)*Δ := by
    change b.start.G^2 * b.a.o.R (b.parameter τ)^2 *
      Optics.weight (b.tide (b.parameter τ)-U) = _
    rw [hr,mul_comm (b.start.G^2),mul_assoc]
  have hl : w.error ≤ exp (-(K*log w.area)) := by
    rw [hd]
    apply (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    change _ ≤ -(K*log (epoch b τ))
    linarith
  obtain ⟨hv,hg,hh⟩ := h w hi hl y hy
  refine ⟨hg,hh,hv.trans_eq ?_⟩
  change exp (K*log (epoch b τ))*max (exp (-2*epoch b τ)) w.error =
    exp (K*log (epoch b τ)-2*epoch b τ)*max 1 Δ
  rw [hd,sub_eq_add_neg,← neg_mul,exp_add,mul_assoc,mul_max_of_nonneg 1 Δ (exp_pos _).le,mul_one]

end Sensor

end
end Tidal.Letter
