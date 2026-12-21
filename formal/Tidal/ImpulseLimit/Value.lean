import Tidal.Scattering.Memory
import Tidal.Liouville.Launch

open Set Filter Topology Metric MeasureTheory
namespace Tidal.ImpulseLimit
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Scattering
open scoped Classical
variable {o : Orbit} {t u c m k : ℝ} {q : Plane} {z : Joint.Space}

/-- Evolve in radial time. The shear offset can always be included
in the second conserved momentum. -/
def sample (t : ℝ) (z : Joint.Space) := (Joint.atTime 0 t z).2.2 1

def value (z : Joint.Space) := limUnder atTop (fun t => sample t z)

def active (z : Joint.Space) := Flux.Active z.2.1

def amount (m k R H : ℝ) := (gain m*R+2*|k|+6*|m| *H)*H

def bound (t : ℝ) (z : Joint.Space) :=
  let x := (Joint.atTime 0 t z).2.1
  amount (z.1 0) (z.1 1) (State.R x) (State.h x)

theorem sample_eq (hz : State.chart o 0 = z.2.1) :
    sample t z = Particle.path o (label 0 z.1) z.2.2 t 1 := by
  rw [Particle.path,Particle.sheet,hz]
  rfl

theorem amount_eq (h₀ : o.a = 0) (hz : State.chart o 0 = z.2.1) (ht : 0 ≤ t) :
    bound t z = amount (z.1 0) (z.1 1) (o.R t) (o.h t) := by
  have he : (Joint.atTime 0 t z).2.1 = State.chart o t := by
    rw [Joint.atTime,projection _ _ ht]
    exact Flux.path h₀ hz ht
  rw [bound,he]
  exact congrArg₂ (amount _ _) (o.area_eq (h₀.le.trans ht)) (Flux.chart_h (h₀.le.trans ht))

theorem error (ha : active z) (ht : 0 ≤ t) :
    |sample t z - value z| ≤ bound t z := by
  obtain ⟨o,h₀,hz⟩ := Flux.exists_orbit ha
  let c := 2*o.h o.a
  have hp : Flight o (Particle.mark o c (z.1 0) (z.1 1))
      (Particle.path o (label 0 z.1) z.2.2) := by
    rw [show Particle.mark o c (z.1 0) (z.1 1) = label 0 z.1 from by
      simp only [Particle.mark,c,sub_self]; rfl]
    exact flies h₀ _ _
  obtain ⟨r,hr,he⟩ := correction hp
  have hr' : value z = r := (hr.congr fun _ => (sample_eq hz).symm).limUnder_eq
  rw [hr',sample_eq hz,amount_eq h₀ hz ht,amount]
  have hs := h₀.le.trans ht
  have hh := he t ht
  rw [show offset o c = 0 from sub_self _,zero_mul,sub_zero] at hh
  have hu := o.hpos hs
  have hn := o.npos hs
  have hd := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (o.n_lt hs).le (abs_nonneg (z.1 0))) hu.le
  have hw : |2*o.n t*z.1 1| ≤ 2*o.h t*|z.1 1| := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*o.n t)]
    gcongr
    exact (o.n_lt hs).le
  rw [abs_le] at hh hw ⊢
  constructor <;> linarith only [hh,hw,hd]

end
end Tidal.ImpulseLimit
