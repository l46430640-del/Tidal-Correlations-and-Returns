import Tidal.Zoom.Rectangle

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff

/-! Polynomial fields for the normalized chart. The one extra
connection variable is the change of the cosine coefficient of
the first shift potential, in units of H(center) sqrt(phi). -/

instance : Fintype Axis := ⟨{.O,.X,.Y,.B},fun i => by cases i <;> simp⟩

abbrev Columns := Axis → Axis → ℝ
abbrev Space := (Fin 8 → ℝ) × ℝ × ℝ × Columns

def coords (p : Polar) : Fin 8 → ℝ := ![p.n,p.H,p.D,p.P,p.J,p.C,p.h,p.ζ]
def pack (p : Polar) (ρ b : ℝ) (C : Columns) : Space := (coords p,ρ,b,C)
def state (x : Space) : Polar :=
  ⟨x.1 0,x.1 1,x.1 2,x.1 3,x.1 4,x.1 5,x.1 6,x.1 7⟩

theorem state_pack (p : Polar) (ρ b : ℝ) (C : Columns) : state (pack p ρ b C) = p := rfl

def time (x : Space) : Space :=
  let p := state x
  let ρ := x.2.1
  let b := x.2.2.1
  (coords p.flow,p.n*ρ,p.P*p.D-b*(2*p.n-p.H),
    fun i => timeRow p.rates (x.2.2.2 i))

def space (x : Space) : Space :=
  let p := state x
  let ρ := x.2.1
  let b := x.2.2.1
  (fun i => ρ*coords p.turn i,0,0,
    fun i j => ρ*spaceRow p.rates (-b*p.ζ) (x.2.2.2 i) j)

theorem time_smooth : ContDiff ℝ ∞ time := by
  unfold time
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_))
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [coords,Polar.flow,state] <;> fun_prop
  · simp only [state]; fun_prop
  · simp only [state]; fun_prop
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  cases j <;> simp only [timeRow,tr,state,Polar.rates] <;> fun_prop

theorem space_smooth : ContDiff ℝ ∞ space := by
  unfold space
  refine ContDiff.prodMk ?_ (ContDiff.prodMk contDiff_const (ContDiff.prodMk contDiff_const ?_))
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [coords,Polar.turn,Polar.bend,state] <;> fun_prop
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  cases j <;> simp only [spaceRow,state,Polar.rates] <;> fun_prop

def law : System Space := ⟨time,space,time_smooth,space_smooth⟩

def component (i j : Axis) (x : Space) := Frame.inner (x.2.2.2 i) (x.2.2.2 j)
theorem component_smooth (i j : Axis) : ContDiff ℝ ∞ (component i j) := by
  unfold component Frame.inner
  fun_prop

variable {p : ℝ → Polar} {ρ b : ℝ → ℝ} {C : ℝ → Columns} {t : ℝ}

theorem dcoords {q : Polar} (hp : Differentiates p q t) :
    HasDerivAt (fun y => coords (p y)) (coords q) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;>
    first | exact hp.H | exact hp.D | exact hp.P | exact hp.C | exact hp.J | exact hp.h |
      exact hp.ζ | exact hp.n

theorem temporal (hp : Differentiates p (p t).flow t)
    (hρ : HasDerivAt ρ ((p t).n*ρ t) t)
    (hb : HasDerivAt b ((p t).P*(p t).D-b t*(2*(p t).n-(p t).H)) t)
    (hC : ∀ i j, HasDerivAt (fun y => C y i j) (timeRow (p t).rates (C t i) j) t) :
    HasDerivAt (fun y => pack (p y) (ρ y) (b y) (C y))
      (law.time (pack (p t) (ρ t) (b t) (C t))) t :=
  (dcoords hp).prodMk (hρ.prodMk (hb.prodMk
    (hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (hC i)))))

theorem spatial {d f : ℝ}
    (hp : HasDerivAt (fun y => coords (p y)) (fun i => d*coords (p t).turn i) t)
    (hC : ∀ i j, HasDerivAt (fun y => C y i j)
      (d*spaceRow (p t).rates (-f*(p t).ζ) (C t i) j) t) :
    HasDerivAt (fun y => pack (p y) d f (C y))
      (law.space (pack (p t) d f (C t))) t :=
  hp.prodMk ((hasDerivAt_const t d).prodMk ((hasDerivAt_const t f).prodMk
    (hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (hC i)))))

end
end Tidal.Zoom
