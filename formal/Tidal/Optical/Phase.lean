import Tidal.Optical.Momentum
import Tidal.Optical.Cyclic

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

variable {o : Orbit} {t c m k : ℝ} {p : ℝ → Plane}

variable {l r : ℝ} (h0 : o.a = 0) (ht : 0 ≤ t)

def position (o : Orbit) (c : ℝ) (z : Space) (t : ℝ) : Plane :=
  ![z.2 0+X o c (marks o c z.1) (ray o c z.1) t,z.2 1+Y o (marks o c z.1) (ray o c z.1) t]

def phase (o : Orbit) (c : ℝ) (z : Space) (t : ℝ) : Space :=
  ((z.1.1,![angle o c z.1 t,piAt o c (z.1.1 0) (z.1.1 1) (ray o c z.1) t]),position o c z t)

def time (o : Orbit) (c : ℝ) (z : Space) := proper o (angle o c z.1) (u o c z.1)

theorem launched (h0 : o.a = 0) (c : ℝ) (z : Space) : phase o c z 0 = z := by
  have ha (x) : A₁ o c 0 x = 0 := h0 ▸ (connection_zero o c x).1
  have hb : A₂ o 0 = 0 := h0 ▸ (connection_zero o c 0).2
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · ext i
    fin_cases i <;> simp [phase,angle,ray,piAt,ha,hb]
  ext i
  fin_cases i <;> simp [phase,position,X,Y,primitive]

theorem point (o : Orbit) (c t l : ℝ) (z : Space) :
    (profile o c t l, phase o c z t) = sample o c t l (z.1.1 0) (z.1.1 1)
      (angle o c z.1 t) (ray o c z.1 t 1) (position o c z t) := by
  refine Prod.ext rfl (Prod.ext (Prod.ext ?_ rfl) rfl)
  ext i
  fin_cases i <;> rfl

include h0 ht

theorem inside (c l : ℝ) (z : Space) : (profile o c t l,phase o c z t) ∈ regular := by
  rw [point]
  exact safe (h0.le.trans ht) ..

theorem dtime (c : ℝ) (z : Space) (hr : r*l = o.R t) :
    HasDerivAt (time o c z) (r • action form energy field (profile o c t l,phase o c z t)) t := by
  have hp : Flight o (mark o c (z.1.1 0) (z.1.1 1)) (ray o c z.1) := flies h0 _ _
  rw [point,angle,← work hp ht _ _ hr]
  exact hp.projects.dproper ht

theorem dphase (c : ℝ) (z : Space) (hr : r*l = o.R t) :
    HasDerivAt (phase o c z) (r • field (profile o c t l,phase o c z t)) t := by
  have hp : Flight o (mark o c (z.1.1 0) (z.1.1 1)) (ray o c z.1) := flies h0 _ _
  have hv := hp.projects
  let q := position o c z t
  let w := sample o c t l (z.1.1 0) (z.1.1 1)
    (angle o c z.1 t) (ray o c z.1 t 1) q
  have he : r • field (profile o c t l,phase o c z t) =
      ((0,![o.R t / √(square w)*transverse w,o.R t / √(square w)*impulse w]),
        ![o.R t / √(square w)*first w,o.R t / √(square w)*second w]) := by
    rw [point,field,smul_smul,← mul_div_assoc]
    change (r*l / √(square w)) • numerator w = _
    rw [hr]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact smul_zero _
    all_goals ext i; fin_cases i <;> rfl
  rw [he]
  refine ((hasDerivAt_const t z.1.1).prodMk (hasDerivAt_pi.mpr ?_)).prodMk
    (hasDerivAt_pi.mpr ?_)
  · intro i
    fin_cases i
    · change HasDerivAt (angle o c z.1) (o.R t / √(square w)*transverse w) t
      apply (hp.angular ht).congr_deriv
      rw [show √(square w) = _ from energy_at ..,show transverse w = _ from transverse_at ..]
      unfold angle
      ring
    exact momentum hp ht l q
  obtain ⟨h₁,h₂⟩ := cyclic hp ht l q
  intro i
  fin_cases i
  · exact ((primitive_deriv (fun _ hs => (hv.cyclic hs c).continuousWithinAt) ht).const_add
      (z.2 0)).congr_deriv h₁
  exact ((primitive_deriv (fun _ hs => (hv.planar hs).continuousWithinAt) ht).const_add
    (z.2 1)).congr_deriv h₂

end
end Tidal.Optical
