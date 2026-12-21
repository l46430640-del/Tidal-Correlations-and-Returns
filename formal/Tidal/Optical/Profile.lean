import Tidal.Optical.Hamilton
import Tidal.Scattering.FinalGauge
import Tidal.Duration.Area

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

variable {o : Orbit} {t c m k : ℝ} {p : ℝ → Plane}

def profile (o : Orbit) (c t l : ℝ) : Background :=
  ![o.R t,(back o t).C,o.j t,o.p t,c+2*(o.h t-o.h o.a),o.φ t,meanA o c t,waveA o t,A₂ o t,l]

def place (o : Orbit) (c t m k x ρ : ℝ) (q : Plane) : Space :=
  ((![m,k],![x,ρ+A₁ o c t x*m+A₂ o t*k]),q)

def sample (o : Orbit) (c t l m k x ρ : ℝ) (q : Plane) : Point :=
  (profile o c t l,place o c t m k x ρ q)

section
variable (o : Orbit) (c t l m k x ρ : ℝ) (q : Plane)

theorem height_at : height (sample o c t l m k x ρ q) = (back o t).F x :=
  ((back o t).F_eq x).symm

theorem twist_at : twist (sample o c t l m k x ρ q) = shear o c t x := rfl

theorem connection_at : connection (sample o c t l m k x ρ q) = A₁ o c t x := rfl

theorem residual_at :
    residual (sample o c t l m k x ρ q) = (back o t).L (mark o c m k) x := by
  unfold residual Sky.L
  rw [twist_at,Particle.shear_eq]
  rfl

theorem transverse_at : transverse (sample o c t l m k x ρ q) = ρ := by
  change ρ+A₁ o c t x*m+A₂ o t*k-A₁ o c t x*m-A₂ o t*k = ρ
  ring

theorem square_at : square (sample o c t l m k x ρ q) =
    ρ^2 + (back o t).mass (mark o c m k) x := by
  rw [square,transverse_at,height_at,residual_at]
  rfl

theorem energy_at : √(square (sample o c t l m k x ρ q)) =
    (back o t).W (mark o c m k) x ρ := by rw [square_at]; rfl

theorem impulse_at : impulse (sample o c t l m k x ρ q) =
    -(back o t).slope (mark o c m k) x - m*waveA o t*sin x*ρ := by
  rw [impulse,height_at,residual_at,transverse_at]
  rfl

theorem first_at : first (sample o c t l m k x ρ q) =
    o.φ t*(m*(back o t).F x^2-shear o c t x*(back o t).L (mark o c m k) x)-A₁ o c t x*ρ := by
  rw [first,height_at,twist_at,residual_at,connection_at,transverse_at]
  rfl

theorem second_at : second (sample o c t l m k x ρ q) =
    o.φ t*(back o t).L (mark o c m k) x-A₂ o t*ρ := by
  rw [second,residual_at,transverse_at]
  rfl

end

theorem safe (ht : o.a ≤ t) (c l m k x ρ : ℝ) (q : Plane) :
    sample o c t l m k x ρ q ∈ regular := by
  change 0 < square _
  rw [square_at]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mass_pos _ _ (back_good ht))

end
end Tidal.Optical
