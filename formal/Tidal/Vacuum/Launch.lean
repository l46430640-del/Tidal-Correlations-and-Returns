import Tidal.Vacuum.Curvature

open Set Filter Topology Real
namespace Tidal.Vacuum
noncomputable section
open Tidal.Frame Tidal.Domain Tidal.Weaver
open scoped Classical ContDiff

/-! The induced spatial metric and the physical expansion of the
future normal in the orthonormal frame. -/

open Axis
variable {g : Weaver.Metric} {p : Point}

def twist (g : Weaver.Metric) (p : Point) (a b : ℝ) :=
  let Γ := gamma (rates g p)
  p.1*(U g p*(a+g.A p*b)*(Γ O Axis.X B+Γ B Axis.X O) +
    V g p*b*(Γ O Y B+Γ B Y O))/N g p

theorem twist_eq (g : Weaver.Metric) (hp : 0 < p.1) (a b : ℝ) : twist g p a b = b := by
  simp only [twist,rates,form,gamma,V,N,Weaver.Metric.D]
  field_simp
  ring

def second (g : Weaver.Metric) (p : Point) (i j : Fin 3) :=
  -gamma (rates g p) (space i) O (space j)/N g p

def Initial (g : Weaver.Metric) (u : Flux.Base) (c l r ε : ℝ) :=
  ∀ x, g.state (Data.area u,x) = Domain.initial u c l r ε x

open Tidal.Data
variable {u : Flux.Base} {c l r ε : ℝ}

namespace Initial

variable (h : Initial g u c l r ε)
include h

theorem values (s : Cylinder g) (x : ℝ) (d : Frame.Vector) :
    eval g (Data.area u,x) d =
      basis u c x {d with o := d.o/density l r ε x} := by
  have hn := density_pos l r ε x
  rw [← values_eq s (show 0 < (Data.area u,x).1 from area_pos u),h]
  funext i
  cases i <;> simp [valuesAt,Domain.initial,encode,pack,Matrix.cons_val,start,basis,
    Data.twist,ell,width]
  ring

theorem lapse (s : Cylinder g) (x : ℝ) :
    N g (Data.area u,x) = ell u/density l r ε x := by
  simpa only [eval,basis,mul_one,mul_one_div] using
    congrFun (h.values s x ⟨1,0,0,0⟩) O

theorem entries (x : ℝ) :
    let p := (Data.area u,x)
    let n := density l r ε x
    g.w p = P u x/n ∧ g.u p = cross (Data.area u) (u 1) l r ε x/n ∧
    g.y p = 0 ∧ g.z p = F u x/n := by
  have hr (i : Fin 10) := congrFun (h x) i
  have a := hr 2
  have b := hr 3
  have e := hr 4
  have f := hr 5
  simp only [Weaver.Metric.state,Domain.initial,encode,start,pack,Matrix.cons_val] at a b e f
  dsimp only
  have hn := density_pos l r ε x
  field_simp at a b e f ⊢
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [a,b,e,f,hn]

theorem twist_size (s : Cylinder g) (x : ℝ) :
    g.D (Data.area u,x) = Data.twist u/density l r ε x := by
  let p := (Data.area u,x)
  have hp : 0 < p.1 := area_pos u
  have hm : g.m p = 1/density l r ε x := congrFun (h x) 0
  have he : (g.D p/g.m p)^2 = exp (u 2) := congrFun (h x) 1
  change g.D p = _
  have hn := density_pos l r ε x
  rw [Data.twist,← he,sqrt_sq (div_pos (g.Dpos hp) (s.mpos hp)).le,hm]
  field_simp

theorem second_eq (s : Cylinder g) (x : ℝ) :
    second g (Data.area u,x) = k u l r ε x := by
  obtain ⟨hw,hu,hy,hz⟩ := h.entries x
  have hn := density_pos l r ε x
  have he := ell_pos u
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [second,h.lapse s,rates,hw,hu,hy,hz,h.twist_size s,form,k,space,gamma,start,tr] <;>
    field_simp
  linarith only [polar u x]

theorem unit (s : Cylinder g) (x : ℝ) : U g (Data.area u,x) = 1 := by
  simpa [eval,basis] using congrFun (h.values s x ⟨0,1,0,0⟩) Axis.X

/-- Measured derivative of the marked length in an arbitrary
launch direction. Holding its frame time component fixed suffices. -/
theorem length_derivative (s : Cylinder g) {T θ : ℝ → ℝ} {t a b : ℝ}
    (hT : T t = u 0) (ht : HasDerivAt T a t) (hx : HasDerivAt θ b t) :
    HasDerivAt (fun z => U g (radius (T z,θ z)))
      (N g (Data.area u,θ t)*a * (P u (θ t)/(2*ell u))) t := by
  let p := (Data.area u,θ t)
  have hp : 0 < p.1 := area_pos u
  have hm := s.mpos hp
  have hw := (Weaver.temporal (s.U.d hp)).unique (s.TU hp)
  have hy := (Weaver.spatial (s.U.d hp) g).unique (s.XU hp)
  rw [(h.entries (θ t)).1] at hw
  rw [(h.entries (θ t)).2.2.1,zero_div] at hy
  have hy' := (mul_eq_zero.mp hy).resolve_left (mul_pos hp hm).ne'
  have hd := (motion (s.U.d hp) ht.neg.exp hx
    (show (exp (-T t),θ t) = p by rw [hT]; rfl)).exp
  convert! hd using 1
  rw [h.lapse s,Pi.neg_apply,hT,hy']
  change _ = exp (g.U p)*(p.1*(-a)*rad g.U p+b*0)
  rw [show exp (g.U p) = 1 from h.unit s _]
  have hn := density_pos l r ε (θ t)
  have he := ell_pos u
  field_simp
  field_simp at hw
  linear_combination -a * hw

end Initial

end
end Tidal.Vacuum
