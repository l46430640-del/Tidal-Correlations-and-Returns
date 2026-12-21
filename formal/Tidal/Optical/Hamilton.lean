import Tidal.Optical.Form

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

/-- R, R cosh s, J, p, the mean of Q, φ, two harmonics of A¹, A²,
and the change from optical time to the chosen unit interval. -/
abbrev Background := Fin 10 → ℝ
abbrev Point := Background × Space

def height (w : Point) := w.1 1-w.1 2*cos (w.2.1.2 0)
def twist (w : Point) := w.1 4-w.1 3*cos (w.2.1.2 0)
def connection (w : Point) := w.1 6+w.1 7*cos (w.2.1.2 0)
def transverse (w : Point) := w.2.1.2 1-connection w*w.2.1.1 0-w.1 8*w.2.1.1 1
def residual (w : Point) := w.2.1.1 1-twist w*w.2.1.1 0

def square (w : Point) := transverse w^2+w.1 5*(w.1 0*height w+
  (w.2.1.1 0*height w)^2+residual w^2)

def regular := {w | 0 < square w}

def energy (w : Point) := w.1 9 * √(square w)

def impulse (w : Point) :=
  -(w.1 5*((w.1 0/2+(w.2.1.1 0)^2*height w)*w.1 2*sin (w.2.1.2 0)
    -residual w*w.2.1.1 0*w.1 3*sin (w.2.1.2 0))) -
    w.2.1.1 0*w.1 7*sin (w.2.1.2 0)*transverse w

def first (w : Point) :=
  w.1 5*(w.2.1.1 0*height w^2-twist w*residual w)-connection w*transverse w
def second (w : Point) := w.1 5*residual w-w.1 8*transverse w

def numerator (w : Point) : Space :=
  ((0,![transverse w,impulse w]),![first w,second w])

def field (w : Point) : Space := (w.1 9 / √(square w)) • numerator w

theorem square_smooth : ContDiff ℝ ∞ square := by
  unfold square residual transverse connection twist height
  fun_prop

theorem regular_open : IsOpen regular := isOpen_lt continuous_const square_smooth.continuous

theorem energy_smooth : ContDiffOn ℝ ∞ energy regular :=
  (show ContDiff ℝ ∞ (fun w : Point => w.1 9) by fun_prop).contDiffOn.mul
    (square_smooth.contDiffOn.sqrt (fun w (h : w ∈ regular) => (show 0 < square w from h).ne'))

theorem numerator_smooth : ContDiff ℝ ∞ numerator := by
  have hi : ContDiff ℝ ∞ impulse := by
    unfold impulse transverse residual height connection twist
    fun_prop
  have ht : ContDiff ℝ ∞ transverse := by unfold transverse connection; fun_prop
  have hf : ContDiff ℝ ∞ first := by
    unfold first height residual connection twist
    fun_prop
  have hs : ContDiff ℝ ∞ second := by unfold second residual twist; fun_prop
  refine (contDiff_const.prodMk (contDiff_pi.mpr ?_)).prodMk (contDiff_pi.mpr ?_)
  · intro i; fin_cases i
    · exact ht
    exact hi
  intro i; fin_cases i
  · exact hf
  exact hs

theorem field_smooth : ContDiffOn ℝ ∞ field regular :=
  ((show ContDiff ℝ ∞ (fun w : Point => w.1 9) by fun_prop).contDiffOn.div
    (square_smooth.contDiffOn.sqrt (fun w (h : w ∈ regular) => (show 0 < square w from h).ne'))
    (fun w (h : w ∈ regular) => (sqrt_pos.mpr (show 0 < square w from h)).ne')).smul numerator_smooth.contDiffOn

end
end Tidal.Optical
