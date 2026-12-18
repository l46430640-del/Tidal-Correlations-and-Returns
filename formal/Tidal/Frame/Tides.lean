import Tidal.Frame.Einstein

open Set Filter Topology Real
namespace Tidal.Frame
noncomputable section
open Turn
open scoped Classical

/-! The electric and magnetic fields from the spacetime connection.
All entries are in units of (n N)^(-2). -/

open Axis

structure Sym (α : Type*) where
  xx : α
  xy : α
  xb : α
  yy : α
  yb : α
  bb : α

def Sym.entry {α : Type*} (M : Sym α) : Fin 3 → Fin 3 → α :=
  ![![M.xx,M.xy,M.xb],![M.xy,M.yy,M.yb],![M.xb,M.yb,M.bb]]

def space : Fin 3 → Axis := ![X,Y,B]
def plus : Fin 3 → Axis := ![Y,B,X]
def minus : Fin 3 → Axis := ![B,X,Y]

def electric (d : Jet) (i j : Fin 3) := curvature d (space i) O O (space j)
def magnetic (d : Jet) (i j : Fin 3) := -curvature d (plus i) (minus i) O (space j)

def E (u b : Rates) : Sym ℝ :=
  ⟨-b.g-u.H*u.w-u.v^2-2*u.w^2+2*u.z^2,
   -2*u.g*u.z-u.H*u.v+u.n*u.v-u.v*u.w-b.z,
   -u.p*u.v,
   b.g+u.H*u.n+u.H*u.w-u.n^2-u.n*u.w-u.p^2-u.v^2-2*u.z^2,
   u.p*u.w,
   -2*u.g^2+u.H*u.n-u.n^2+u.n*u.w-u.p^2-2*u.z^2⟩

def M (u b : Rates) : Sym ℝ :=
  ⟨-u.g*u.v+u.H*u.z+b.v+4*u.w*u.z,
   -u.g*u.H+u.g*u.n-2*u.g*u.w+u.v*u.z-b.w,
   -u.g*u.p,
   -u.g*u.v-u.H*u.z+u.n*u.z-b.v-2*u.w*u.z,
   -u.p*u.z,
   2*u.g*u.v-u.n*u.z-2*u.w*u.z⟩

theorem Equations.electric {d : Jet} (h : Equations d) (i j : Fin 3) :
    Frame.electric d i j = (E d.u d.b).entry i j := by
  have hr : d.t.H = d.u.H*tr d.u-d.u.a*(d.u.a+d.u.g)-2*(d.u.g^2+d.u.v^2)-d.b.a-d.b.g := by
    have ht := h.ray
    unfold Ray at ht
    linarith only [ht]
  fin_cases i <;> fin_cases j <;>
    simp [Frame.electric,Frame.space,E,Sym.entry,curvature,derivative,contract,gamma,bracket,
      h.w,h.v,h.n,h.p,hr,tr] <;> ring

theorem Equations.magnetic {d : Jet} (h : Equations d) (i j : Fin 3) :
    Frame.magnetic d i j = (M d.u d.b).entry i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Frame.magnetic,Frame.space,plus,minus,M,Sym.entry,curvature,derivative,contract,gamma,bracket,
      h.density,h.twist,tr] <;> linarith only [h.momentum]

def combine (e b : Sym ℝ) : Sym ℂ :=
  ⟨⟨e.xx,b.xx⟩,⟨e.xy,b.xy⟩,⟨e.xb,b.xb⟩,⟨e.yy,b.yy⟩,⟨e.yb,b.yb⟩,⟨e.bb,b.bb⟩⟩

def W (u b : Rates) := combine (E u b) (M u b)
def Weyl (d : Jet) (i j : Fin 3) : ℂ := ⟨electric d i j,magnetic d i j⟩

theorem Equations.weyl {d : Jet} (h : Equations d) (i j : Fin 3) :
    Weyl d i j = (W d.u d.b).entry i j := by
  rw [Weyl,h.electric,h.magnetic]
  fin_cases i <;> fin_cases j <;> rfl

theorem Constraints.trace {u b : Rates} (h : Constraints u b) :
    (W u b).xx + (W u b).yy + (W u b).bb = 0 := by
  apply Complex.ext <;> simp [W,E,M,combine] <;> linarith only [h.energy]

end
end Tidal.Frame
