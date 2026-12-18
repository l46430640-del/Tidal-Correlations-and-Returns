import Tidal.Intrinsic.Scalar

open Set Filter Topology Real
namespace Tidal.Intrinsic
noncomputable section
open Tidal.Frame Tidal.Data Axis
open scoped Classical ContDiff

/-! Contracted Codazzi in the same frame. In the transverse equation
the derivative of k₃₃ cancels before using any field equation. -/

abbrev Form := ℝ → Index → Index → ℝ

def cov (u : Flux.Base) (c x : ℝ) (K : Form) (a i j : Index) :=
  dir u c x a (fun y => K y i j) -
    ∑ m, (coeff u c x a i m*K x m j + coeff u c x a j m*K x i m)

def momentum (u : Flux.Base) (c x : ℝ) (K : Form) (i : Index) :=
  ∑ j, (cov u c x K j j i-cov u c x K i j j)

theorem reduce (u : Flux.Base) (c x : ℝ) (K : Form) (h : ∀ i j, K x i j = K x j i) :
    momentum u c x K =
      ![deriv (fun y => K y 2 0) x/width u,deriv (fun y => K y 2 1) x/width u + F u x/ell u*K x 0 2,
        -(deriv (fun y => K y 0 0) x + deriv (fun y => K y 1 1) x)/width u -
          F u x/ell u*K x 0 1] := by
  funext i
  fin_cases i <;> simp +decide [momentum,cov,dir,koszul,triad,signs,
    Fin.sum_univ_three,h 1 0,h 2 0,h 2 1] <;> ring

variable {u : Flux.Base} {r : ℝ}

theorem entry (u : Flux.Base) (l r ε x : ℝ) (i j : Index) :
    k u l r ε x i j = (doubled u l r ε x).entry i j / (2*ell u) := by
  rw [eq_div_iff (mul_pos two_pos (ell_pos u)).ne',mul_comm,Data.matrix]

theorem symmetric (u : Flux.Base) (l r ε x : ℝ) (i j : Index) :
    k u l r ε x i j = k u l r ε x j i := by
  simp only [entry]
  fin_cases i <;> fin_cases j <;> rfl

theorem transverse (u : Flux.Base) (c l r ε x : ℝ) :
    momentum u c x (k u l r ε) =
      ![0,0,(F u x*cross (area u) (u 1) l r ε x-2*area u*deriv (density l r ε) x)/(2*ell u^2)] := by
  have hd := (ddensity l r ε x).differentiableAt
  have hp : DifferentiableAt ℝ (P u) x := by unfold P; fun_prop
  have hw := width_pos u
  have ha := area_pos u
  rw [reduce _ _ _ _ (symmetric u l r ε x)]
  have he : deriv (fun y => 2*density l r ε y + P u y) x = 2*deriv (density l r ε) x + deriv (P u) x :=
    ((hd.hasDerivAt.const_mul 2).add hp.hasDerivAt).deriv
  simp [entry,doubled,Sym.entry,he,ell]
  field_simp
  ring

theorem codazzi (hp : u 1 ≠ 0) (hr : 0 < r) (c l ε x : ℝ) :
    momentum u c x (k u l r ε) = 0 := by
  rw [transverse,F,product hr hp,sub_self,zero_div]
  funext i
  fin_cases i <;> rfl

end
end Tidal.Intrinsic
