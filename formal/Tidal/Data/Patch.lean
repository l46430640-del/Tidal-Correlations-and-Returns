import Tidal.Data.Slice

open Set Filter Topology Real
namespace Tidal.Data
noncomputable section
open Turn Tidal.Frame
open scoped Classical ContDiff

/-! Exact agreement on open plateaus, for the full spatial metric
and second fundamental form, including zero perturbation. -/

open Flux Selection Shadow Axis
variable {u : Base} {l r ε x l' : ℝ} {a : Train}

structure Initial (o : Orbit) (u : Base) (l : ℝ) : Prop where
  zero : o.a = 0
  R : o.R 0 = area u
  s : o.s 0 = 0
  p : o.p 0 = u 1
  n : o.n 0 = exp l
  φ : o.φ 0 = exp (u 2)

theorem initial (h : Launch a (datum u l)) : Initial a.o u l := by
  have he := h.chart_zero
  rw [datum_eq] at he
  have hh (i : Fin 5) := congrFun he i
  have ht : a.o.T 0 = u 0 := hh 0
  refine ⟨h.start,?_,hh 1,hh 2,?_,?_⟩
  · rw [← a.o.area_eq h.start.le,ht]; rfl
  · have hn : log (a.o.n 0) = l := hh 3
    rw [← hn,exp_log (a.o.npos h.start.le)]
  · have hd : log (a.o.φ 0) = u 2 := hh 4
    rw [← hd,exp_log (a.o.φpos h.start.le)]

variable {o : Orbit}

theorem Initial.basis_eq (h : Initial o u l) (c x : ℝ) (d : Frame.Vector) :
    values o c 0 x d = basis u c x d := by
  have he := connection_zero o c x
  rw [h.zero] at he
  funext i
  cases i <;> simp [values,basis,shear,h.zero,h.R,h.s,h.p,h.φ,he.1,he.2,lapse,U,V,Frame.base,
    Frame.root,cone,Q,ell,width,twist,pow_two,mul_assoc]

theorem Initial.lapse_eq (h : Initial o u l) (x : ℝ) : lapse o 0 x = ell u := by
  simp [lapse,h.R,h.s,h.φ,Frame.root,cone,ell,width,twist]
  ring

def Plateau (r ε x δ : ℝ) := (fun y => ε*bump r y) =ᶠ[𝓝 x] fun _ => δ

theorem Plateau.rates {δ : ℝ} (he : Plateau r ε x δ) (u : Base) (l : ℝ) :
    start u l r ε x = start u (l+δ) r 0 x := by
  have hv : ε*slope r x = 0 := by
    have ha := ((contDiff_infty_iff_deriv.mp (bump_smooth r)).1 x).hasDerivAt
    have hd : ε*deriv (bump r) x = 0 := by
      rw [← (ha.const_mul ε).deriv,he.deriv_eq,deriv_const']
    rw [slope,← mul_div_assoc,hd,zero_div]
  have hn : density l r ε =ᶠ[𝓝 x] fun _ => exp (l+δ) := by
    filter_upwards [he] with y hy
    rw [density,show ε*bump r y = δ from hy]
  have hn' : density (l+δ) r 0 = fun _ => exp (l+δ) := by
    funext y; simp [density]
  have hx : cross (area u) (u 1) l r ε x = 0 := by
    unfold cross
    rw [mul_right_comm _ (density ..),mul_assoc _ ε,hv]
    ring
  simp only [start,hx,hn.eq_of_nhds,hn.deriv_eq,hn']
  simp [cross]

theorem Initial.rates_eq (h : Initial o u l) (r x : ℝ) :
    (pose o 0 x).rates = start u l r 0 x := by
  have hn : density l r 0 = fun _ => exp l := by funext y; simp [density]
  simp [pose,Polar.rates,Orbit.j,Orbit.h,Turn.H,h.R,h.s,h.p,h.n,h.φ,tilt,spin,cone,start,
    P,F,twist,hn,cross,sq_sqrt (exp_pos (u 2)).le]

def Matches (o : Orbit) (u : Base) (c l r ε x : ℝ) :=
  (∀ d, values o c 0 x d = basis u c x d) ∧ lapse o 0 x = ell u ∧
  (pose o 0 x).rates = start u l r ε x ∧
  ∀ i j, -gamma (pose o 0 x).rates (space i) O (space j)/lapse o 0 x = k u l r ε x i j

theorem matches_plateau {δ : ℝ} (ha : Launch a (datum u (l+δ))) (he : Plateau r ε x δ)
    (c : ℝ) : Matches a.o u c l r ε x := by
  have h := initial ha
  have ht := (h.rates_eq r x).trans (he.rates u l).symm
  refine ⟨h.basis_eq c x,h.lapse_eq x,ht,?_⟩
  intro i j
  rw [ht,h.lapse_eq]
  rfl

theorem matches_zero (ha : Launch a (datum u l)) (c r x : ℝ) : Matches a.o u c l r 0 x := by
  have h := initial ha
  refine ⟨h.basis_eq c x,h.lapse_eq x,h.rates_eq r x,?_⟩
  intro i j
  rw [h.rates_eq r,h.lapse_eq]
  rfl

end
end Tidal.Data
