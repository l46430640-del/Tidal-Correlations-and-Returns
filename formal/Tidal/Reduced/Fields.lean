import Tidal.Horizon.Dependence
import Tidal.Quadrature.Slice

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Reduced
noncomputable section
open scoped NNReal

open Real Weaver Quadrature
open scoped ContDiff ENat
variable {g G : World} {A B a b s t x y z P P' r v θ κ c : ℝ}
  {d e : Collar.Piece} {p : Point} {o : Turn.Orbit} {τ σ R V : ℝ → ℝ}

abbrev Index := Fin 6 ⊕ Bool
abbrev Vector := Index → ℝ
abbrev Field := Point → Vector

def join (v : AreaWave.State) (f q : ℝ) : Vector
  | .inl i => v i
  | .inr false => f
  | .inr true => q
def six (v : Vector) : AreaWave.State := fun i => v (.inl i)
def height (v : Vector) := v (.inr false)
def shear (v : Vector) := v (.inr true)
def speed (v : Vector) := exp (six v 0)
def full (g : World) (p : Point) := join (g.v p) (g.f p) (g.q p)
def slice (A : ℝ) (d : Collar.Piece) (x : ℝ) :=
  join (Moor.data A d x) (d.p .f x) (d.q x)
def speeds (p : Stability.Basis Index) := join (AreaWave.speeds (six p.2)) 0 0
def flux (p : Stability.Basis Index) := join (AreaWave.force (six p.2))
  ((six p.2 2+six p.2 3)/2) (exp (-(p.1+height p.2))*((six p.2 4+six p.2 5)/2))

theorem join_eq (v w : AreaWave.State) (a b c d : ℝ) :
    join v a b = join w c d ↔ v = w ∧ a = c ∧ b = d := by
  refine ⟨fun h => ⟨congrArg six h,congrArg height h,congrArg shear h⟩,?_⟩
  rintro ⟨rfl,rfl,rfl⟩
  rfl

theorem smooth_six : ContDiff ℝ ∞ (fun p : Stability.Basis Index => six p.2) :=
  contDiff_pi.mpr fun i => (contDiff_apply ℝ ℝ (.inl i : Index)).comp contDiff_snd

def system : Stability.System Index where
  V := speeds
  F := flux
  velocity := by
    apply contDiff_pi.mpr
    rintro (i|i)
    · exact contDiff_pi.mp (AreaWave.equations.velocity.comp smooth_six) i
    cases i <;> exact contDiff_const
  force := by
    apply contDiff_pi.mpr
    rintro (i|i)
    · exact contDiff_pi.mp (AreaWave.equations.force.comp smooth_six) i
    cases i <;> simp only [flux,join,six,height] <;> fun_prop

theorem velocity (p : Stability.Basis Index) (i : Index) :
    |system.V p i| ≤ speed p.2 := by
  rcases i with i|i
  · fin_cases i <;> simp [system,speeds,join,AreaWave.speeds,speed,abs_of_pos (exp_pos _),
      le_of_lt (exp_pos _)]
  cases i <;> exact (abs_zero.trans_le (exp_pos _).le)

theorem sol (h : Solution P g) : Stability.Sol system P (full g) := by
  constructor
  · apply contDiff_pi.mpr
    rintro (i|i)
    · exact h.driven.field i
    cases i
    · exact h.first.smooth
    exact h.second.smooth
  · intro t x
    exact (join_eq ..).mpr ⟨h.driven.period t x,h.first.loop t x,h.second.loop t x⟩
  intro p
  funext i
  rcases i with i|i
  · exact (AreaWave.value (h.driven.field i).contDiffAt).unique (equation h.driven p i)
  cases i
  · change rad g.f p = AreaWave.w g.v p - 0 * ang g.f p
    rw [zero_mul,sub_zero]
    exact (AreaWave.value h.first.smooth.contDiffAt).unique (h.height p)
  · change rad g.q p = Quadrature.flux g.f g.v p - 0 * ang g.q p
    rw [zero_mul,sub_zero]
    exact (AreaWave.value h.second.smooth.contDiffAt).unique (h.potential p)

theorem through (h : Through P A d g) (x : ℝ) : full g (A,x) = slice A d x :=
  (join_eq ..).mpr ⟨congrFun h.start x,congrFun h.initial_f x,congrFun h.initial_q x⟩

theorem germ (h : d.Germ e x) (A : ℝ) : slice A d x = slice A e x :=
  (join_eq ..).mpr ⟨Moor.at_point h A,(h.field .f).self_of_nhds,h.q.self_of_nhds⟩

end
end Tidal.Reduced
