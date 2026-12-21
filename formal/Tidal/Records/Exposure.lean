import Tidal.Records.Histogram
import Tidal.Records.Spectra
import Tidal.Replica.Clock

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Records
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Replica
open Chronicles Transits Generic
open scoped ContDiff ENat Classical
variable {s : Model} {r : Reference} {x y t T a b E P d C δ τ : ℝ} {G W : World}
  {A J B : Set ℝ} {p : Weaver.Point} {γ ψ F D Z Q : ℝ → ℝ} {R U : ℕ → ℝ}

def intensity (s : Model) (γ : ℝ → ℝ) (T : ℝ) :=
  (s.scalar (T,γ T)).re/s.theta (T,γ T)^4

theorem strength (h : Copy s r t (γ (r.clock t))) :
    intensity s γ (r.clock t) = Chronicles.intensity r.o (r.line γ) t := by
  change (s.scalar (r.site t (γ (r.clock t)))).re/s.theta (r.site t (γ (r.clock t)))^4 = _
  rw [h.scalar,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,h.expansion,mul_pow,mul_div_mul_left _ _ (pow_ne_zero _ (r.positive s).ne')]
  rfl

def triple (s : Model) (γ : ℝ → ℝ) (a b : ℝ) : Images.Triple :=
  (observed s γ a,observed s γ b,∫ T in a..b, density s γ T)

theorem window_eq (hab : a ≤ b) (h : ∀ t ∈ Icc a b, Copy s r t (γ (r.clock t))) :
    triple s γ (r.clock a) (r.clock b) = Chronicles.triple r.o (r.line γ) a b := by
  have hu := (h a (left_mem_Icc.mpr hab)).index
  have hv := (h b (right_mem_Icc.mpr hab)).index
  rw [triple,observed,observed,Replica.integral hab h]
  exact congrArg₂ Prod.mk hu (congrArg₂ Prod.mk hv rfl)

def lift (r : Reference) (F : ℝ → ℝ) (T : ℝ) := r.clock (F (r.time T))

theorem lift_clock (ht : r.o.a ≤ t) (L : ℝ → ℝ) : lift r L (r.clock t) = r.clock (L t) := by
  rw [lift,Reference.left ht]

structure Dates (A : Set ℝ) (L H : ℝ → ℝ) : Prop where
  between : ∀ᶠ t in atTop, t ∈ A → L t < t ∧ t < H t
  late : ∀ b, ∀ᶠ t in atTop, t ∈ A → b ≤ L t

variable {L H : ℝ → ℝ}

theorem Dates.lifted (d : Dates A L H) (h : Match r A F J Z) :
    Dates J (lift r L) (lift r H) := by
  constructor
  · apply forward r
    filter_upwards [d.between,d.late r.o.a,h.hits] with t ht hl hh hj
    obtain ⟨hu,hv⟩ := ht (hh.mpr hj)
    have he := hl (hh.mpr hj)
    have hf := he.trans hu.le
    rw [lift_clock hf,lift_clock hf]
    exact ⟨r.order he hf hu,r.order hf (hf.trans hv.le) hv⟩
  intro b
  obtain ⟨N,hN⟩ := eventually_atTop.mp (r.late.eventually (eventually_ge_atTop b))
  apply forward r
  filter_upwards [d.late N,h.hits,eventually_ge_atTop r.o.a] with t hl hh ht hj
  rw [lift_clock ht]
  exact hN _ (hl (hh.mpr hj))

theorem Dates.available (d : Dates A L H) (hc : Copies s r γ) :
    ∀ᶠ t in atTop, t ∈ A → L t ≤ H t ∧ ∀ w ∈ Icc (L t) (H t), Copy s r w (γ (r.clock w)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  filter_upwards [d.between,d.late N] with t ht hl he
  exact ⟨(ht he).1.le.trans (ht he).2.le,fun w hw => hN w ((hl he).trans hw.1)⟩

end
end Tidal.Records
