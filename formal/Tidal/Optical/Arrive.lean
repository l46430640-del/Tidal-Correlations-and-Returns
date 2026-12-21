import Tidal.Optical.Travel
import Tidal.Optical.End

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

variable {o : Orbit} {t c m k : ℝ} {p : ℝ → Plane}

variable {l : ℝ}

def shift (o : Orbit) (c : ℝ) (z : Launch) : Plane :=
  ![limUnder atTop (X o c (marks o c z) (ray o c z)),
    limUnder atTop (Y o (marks o c z) (ray o c z))]

def correction (g : FinalGauge o c) (m : Plane) (x : ℝ) :=
  g.first x*m 0+2*o.n o.a*m 1

def land (g : FinalGauge o c) (z : Space) : Space :=
  (adjust (correction g) (transfer o (polar o c) z.1),z.2+shift o c z.1)

def duration (o : Orbit) (c : ℝ) (z : Space) :=
  Duration.stop o (angle o c z.1) (u o c z.1)

theorem momentum_land (g : FinalGauge o c) (z : Space) :
    mechanical g (land g z) = limitMap o (polar o c) z.1 1 := by
  let p := limitMap o (polar o c) z.1
  change p 1 + (g.first (p 0)*z.1.1 0+2*o.n o.a*z.1.1 1) -
    g.first (p 0)*z.1.1 0-2*o.n o.a*z.1.1 1 = p 1
  ring

namespace Travel
variable (h : Travel o l)
include h

theorem arrives (a : Mark) (q : Plane) : Tendsto (path o a q) atTop (𝓝 (endpoint o a q)) := by
  let c := a.c+2*o.h o.a
  obtain ⟨g⟩ := exists_gauge h.zero c
  have hp := flies h.zero a q
  have he : mark o c a.m a.k = a := by simp [c,mark]
  have hv : Flight o (mark o c a.m a.k) (path o a q) := he.symm ▸ hp
  obtain ⟨r,hr,_⟩ := g.settles hv
  let b := limUnder atTop (fun t => path o a q t 0)
  have hb : Tendsto (path o a q) atTop (𝓝 (![b,r] : Plane)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    fin_cases i
    · exact (h.angle_limit hp).1
    exact hr
  rw [endpoint,hb.limUnder_eq]
  exact hb

theorem translations (c : ℝ) (z : Launch) :
    let x := X o c (marks o c z) (ray o c z)
    let y := Y o (marks o c z) (ray o c z)
    Tendsto x atTop (𝓝 (shift o c z 0)) ∧ Tendsto y atTop (𝓝 (shift o c z 1)) ∧
      ∀ t ≥ 0, |x t-shift o c z 0| ≤ firstBound o c*(l-horizon o t) ∧
        |y t-shift o c z 1| ≤ secondBound o*(l-horizon o t) := by
  have hv := (flies h.zero (marks o c z) z.2).projects
  obtain ⟨hx,ex⟩ := h.bound fun t ht =>
    ⟨_,primitive_deriv (fun _ hs => (hv.cyclic hs c).continuousWithinAt) ht,(cyclic_le hv ht c).1⟩
  obtain ⟨hy,ey⟩ := h.bound fun t ht =>
    ⟨_,primitive_deriv (fun _ hs => (hv.planar hs).continuousWithinAt) ht,(cyclic_le hv ht c).2⟩
  exact ⟨hx,hy,fun t ht => ⟨ex t ht,ey t ht⟩⟩

theorem ends (g : FinalGauge o c) (z : Space) : Ends o c (state z) (state (land g z)) := by
  have hp := h.arrives (marks o c z.1) z.1.2
  have hx := tendsto_pi_nhds.mp hp 0
  obtain ⟨ex,ey,_⟩ := h.translations c z.1
  refine ⟨rfl,rfl,ex.const_add _,ey.const_add _,hx,?_⟩
  have ha := g.mean_end.add (g.wave_end.mul ((continuous_cos.tendsto _).comp hx))
  have hb := ((lapse_limit o).const_sub (o.n o.a)).const_mul 2
  rw [sub_zero] at hb
  have he := ((tendsto_pi_nhds.mp hp 1).add (ha.mul_const (z.1.1 0))).add
    (hb.mul_const (z.1.1 1))
  rw [add_assoc] at he
  exact he

theorem tends (g : FinalGauge o c) (z : Space) :
    Tendsto (phase o c z) atTop (𝓝 (land g z)) := by
  obtain ⟨_,_,h₁,h₂,h₃,h₄⟩ := h.ends g z
  refine (tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr ?_)).prodMk_nhds
    (tendsto_pi_nhds.mpr ?_)
  · intro i; fin_cases i
    · exact h₃
    exact h₄
  intro i; fin_cases i
  · exact h₁
  exact h₂

theorem stops (c : ℝ) (z : Space) :
    Tendsto (time o c z) atTop (𝓝 (duration o c z)) :=
  (h.proper (flies h.zero (marks o c z.1) z.1.2).projects).1

end Travel

end
end Tidal.Optical
