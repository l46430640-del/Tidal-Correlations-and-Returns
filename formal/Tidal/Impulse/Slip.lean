import Tidal.Impulse.Radius

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Impulse
noncomputable section
open scoped NNReal

open Real Turn Pilot Weighted Evolve
open scoped ContDiff ENat
variable {o : Orbit} {m : Charge} {g : Quadrature.World} {p d : Collar.Piece}
  {a b r x t u T E H S M A B P κ c θ ρ : ℝ} {k : ℕ} {f h : ℝ → ℝ}
open Landing

def fd (g : Quadrature.World) (o : Orbit) (κ θ t x : ℝ) :=
  g.f (clock o κ t,x)-original o (exp κ) t θ .f x
def qd (g : Quadrature.World) (o : Orbit) (κ c θ t x : ℝ) :=
  g.q (clock o κ t,x)-potential o (exp κ) c t (θ+exp κ*x)
def ld (g : Quadrature.World) (o : Orbit) (κ t x : ℝ) :=
  g.ell (clock o κ t,x)-log (o.n t)
def dd (g : Quadrature.World) (o : Orbit) (κ t x : ℝ) :=
  g.twist (clock o κ t,x)-twist o t

structure Slip (g : Quadrature.World) (o : Orbit) (κ c θ t x E : ℝ) : Prop where
  active : o.a ≤ t
  unit : E ≤ 1
  area : E ≤ radius o κ t
  square : E ≤ radius o κ t^2
  f : Control 1 1 x (fd g o κ θ t) E
  q : Control 1 1 x (qd g o κ c θ t) E
  l : Control 1 1 x (ld g o κ t) E
  d : Control 1 1 x (dd g o κ t) E

theorem derivative (hf : Control 1 1 x f E) : |deriv f x| ≤ E := by
  simpa [Weighted.one,iteratedDeriv_one] using hf.bounds 1 le_rfl

theorem weighted (hf : Control 1 1 x f E) (he : E ≤ 1) (hm : 1 ≤ M)
    (h : E ≤ M*S) : Bound x S f M :=
  ⟨hf.smooth.differentiableAt (by simp),hf.value.trans (he.trans hm),(derivative hf).trans h⟩

theorem slip (h : Recover.Strip o κ c θ u k g) (hs : Quadrature.Solution P g)
    (hk : 1 ≤ k) (ht : t ∈ Icc o.a u) (x : ℝ) :
    Slip g o κ c θ t x (exp (-3*clock o κ u)) := by
  have ha := h.positive
  have he : clock o κ t ≤ clock o κ u := add_le_add_left (o.T_le ht.1 ht.2) _
  have hn := (h.lower hk).near t ht
  have hd := hn.diagonal x
  rw [hs.rebuild,Moor.radial ht.1] at hd
  refine ⟨ht.1,exp_le_one_iff.mpr (by linarith only [ha]),
    exp_le_exp.mpr (by linarith only [ha,he]),?_,hn.height x,hn.potential x,?_,?_⟩
  · rw [radius,sq,← exp_add,exp_le_exp]; linarith only [ha,he]
  · have hl := (hd 0).scale (-1)
    rw [abs_neg,abs_one,one_mul] at hl
    apply hl.cong
    filter_upwards with y
    simp [ld,Quadrature.World.ell,AreaWave.l,Amplify.col,Meridian.arc,Meridian.image,
      AreaWave.pack,Meridian.logSpeed,row]
    ring
  · have hh := (hd 1).scale (1/2)
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hh
    apply (hh.mono (mul_le_of_le_one_left (exp_pos _).le (by norm_num))).cong
    filter_upwards with y
    simp [dd,Quadrature.World.twist,AreaWave.b,Amplify.col,Meridian.arc,Meridian.image,
      AreaWave.pack,Frame.pose,row,log_sqrt (o.φpos ht.1).le,twist]
    ring

end
end Tidal.Impulse
