import Tidal.ClockLimit.Redshift

open Set Filter Topology Metric MeasureTheory
namespace Tidal.ClockLimit
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Regularity Pilot
open scoped ContDiff Classical
open Particle (Velocity)
variable {s : Model} {Y : ℕ → World} {hY : ∀ n, Solution s.P (Y n)}
  {ι : Type} {l : Filter ι} {p : Point} {t A B x ε : ℝ} {b : Launch} {d : Bool}

open FreeFall Reduced
variable {Z : Set Fields} {M : ℝ}

def initialMomenta (K : ℝ) (g : Marked.Base) (p : ℝ × Fields × Three) : Launch :=
  let z := p.2.1
  let u := p.2.2
  let a := exp (height z.2/2)*u.1
  let b := exp (-z.1-height z.2/2)*u.2.1+shear z.2*a
  let c := lapse K z/speed z.2 * u.2.2 + a*g 0 p.1 + b*g 1 p.1
  (pair a b,pair p.1 c)

theorem initial_continuous (s : Model) : Continuous (initialMomenta s.K s.b) := by
  have hg (i) := (s.initial.smooth i).continuous
  have h := lapse_continuous s.K
  unfold initialMomenta pair
  apply Continuous.prodMk <;> apply continuous_pi <;> intro i <;> fin_cases i <;>
    simp [height,shear,speed,six] <;> fun_prop (disch := intro; positivity)

theorem initial (s : Model) (b : Launch) :
    let v := tangentAt s b.1 b.2 s.A
    initialMomenta s.K s.b (b.2 0,fields s s.A (b.2 0),v.x,v.y,v.b) = b := by
  let v := tangentAt s b.1 b.2 s.A
  let p := (s.A,b.2 0)
  change (pair (s.U p * v.x) (s.V p * v.y+s.g.q p*(s.U p*v.x)),
    pair (b.2 0) (s.Bx p * v.b+s.U p*v.x*s.b 0 (b.2 0)+(s.V p*v.y+s.g.q p*(s.U p*v.x))*s.b 1 (b.2 0))) = b
  obtain ⟨_,ha,hb,hc⟩ := FreeFall.launch s b.1 b.2
  rw [Model.G,Model.H,Marked.data,Marked.data] at hc
  rw [show s.U p * v.x = _ from ha,show s.V p * v.y + s.g.q p*b.1 0 = _ from hb,
    show s.Bx p * v.b + b.1 0*s.b 0 (b.2 0) + b.1 1*s.b 1 (b.2 0) = _ from hc]
  exact Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)

/-- One compact set contains every launch with a prescribed boost cap,
for all metrics under consideration. -/
def launchSet (s : Model) (Z : Set Fields) (M : ℝ) :=
  initialMomenta s.K s.b '' (Icc 0 s.P ×ˢ Z ×ˢ block M)

theorem bounded (s : Model) (hz : IsCompact Z) (M : ℝ) :
    IsCompact (launchSet s Z M) :=
  (isCompact_Icc.prod (hz.prod (block_compact M))).image (initial_continuous s)

theorem enclosed (hx : b.2 0 ∈ Icc 0 s.P) (hz : fields s s.A (b.2 0) ∈ Z)
    (hv : (tangentAt s b.1 b.2 s.A).G ≤ M) : b ∈ launchSet s Z M := by
  have hu := (free s b.1 b.2 s.A le_rfl).1
  obtain ⟨_,ha,hb,hc⟩ := Velocity.spatial hu
  let v := tangentAt s b.1 b.2 s.A
  refine ⟨(b.2 0,fields s s.A (b.2 0),v.x,v.y,v.b),⟨hx,hz,?_,?_,?_⟩,initial s b⟩
  · exact abs_le.mp (ha.le.trans hv)
  · exact abs_le.mp (hb.le.trans hv)
  exact abs_le.mp (hc.le.trans hv)

end
end Tidal.ClockLimit
