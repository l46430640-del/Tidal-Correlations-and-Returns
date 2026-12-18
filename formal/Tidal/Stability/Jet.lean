import Tidal.Stability.Rules

open Set Filter Topology Real
namespace Tidal.Stability
noncomputable section
open Domain
open scoped Classical ContDiff

/-! Close a system for any prescribed derivative by adjoining
the spatial derivative at the same time. -/

abbrev Levels (ι : Type) := Fin 3 × ι

variable {ι : Type} [Fintype ι] {P : ℝ} {E : System ι} {f : Point → Vec ι}

def stack (a b c : Vec ι) : Vec (Levels ι) := fun i => ![a,b,c] i.1 i.2
def layer (k : Fin 3) (a : Vec (Levels ι)) : Vec ι := fun i => a (k,i)

theorem smooth_stack {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {a b c : α → Vec ι} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (fun x => stack (a x) (b x) (c x)) := by
  apply contDiff_pi.mpr
  rintro ⟨k,i⟩
  fin_cases k
  · exact contDiff_pi.mp ha i
  · exact contDiff_pi.mp hb i
  exact contDiff_pi.mp hc i

theorem smooth_layer (k : Fin 3) : ContDiff ℝ ∞ (layer (ι := ι) k) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ (k,i)

def base (u : Basis (Levels ι)) : Basis ι := (u.1,layer 0 u.2)
def rate (k : Fin 3) (r : ℝ) (u : Basis (Levels ι)) : Basis ι := (r,layer k u.2)

def extra (E : System ι) (k : Fin 3) (r : ℝ) (u : Basis (Levels ι)) : Vec ι :=
  fderiv ℝ E.F (base u) (rate k r u) - fderiv ℝ E.V (base u) (rate k r u)*layer 1 u.2

theorem smooth_base : ContDiff ℝ ∞ (base (ι := ι)) :=
  contDiff_fst.prodMk ((smooth_layer _).comp contDiff_snd)

theorem smooth_extra (E : System ι) (k : Fin 3) (r : ℝ) :
    ContDiff ℝ ∞ (extra E k r) := by
  have hd : ContDiff ℝ ∞ (rate (ι := ι) k r) :=
    contDiff_const.prodMk ((smooth_layer _).comp contDiff_snd)
  have he {F : Basis ι → Vec ι} (hf : ContDiff ℝ ∞ F) :=
    ((hf.fderiv_right (m := ∞) (by simp)).comp smooth_base).clm_apply hd
  exact (he E.force).sub ((he E.velocity).mul ((smooth_layer _).comp contDiff_snd))

def extend (E : System ι) (v : Point) : System (Levels ι) where
  V u := stack (E.V (base u)) (E.V (base u)) (E.V (base u))
  F u := stack (E.F (base u)) (extra E 1 0 u) (extra E 2 v.1 u)
  velocity := smooth_stack (E.velocity.comp smooth_base)
    (E.velocity.comp smooth_base) (E.velocity.comp smooth_base)
  force := smooth_stack (E.force.comp smooth_base) (smooth_extra ..) (smooth_extra ..)

def jet (v : Point) (f : Point → Vec ι) (p : Point) := stack (f p) (X f p) (D v f p)

theorem prolong (hf : Sol E P f) (v : Point) : Sol (extend E v) P (jet v f) := by
  refine ⟨smooth_stack hf.smooth (smooth_D hf.smooth _) (smooth_D hf.smooth v),?_,?_⟩
  · intro t y
    change stack (f (t,y+P)) (D (0,1) f (t,y+P)) (D v f (t,y+P)) = _
    rw [show f (t,y+P) = f (t,y) from hf.period t y,
      show D (0,1) f (t,y+P) = D (0,1) f (t,y) from periodic hf _ t y,
      show D v f (t,y+P) = D v f (t,y) from periodic hf v t y]
    rfl
  intro p
  funext ⟨k,i⟩
  fin_cases k
  · exact congrFun (hf.flow p) i
  · exact congrFun (differentiated hf (0,1) p) i
  exact congrFun (differentiated hf v p) i

end
end Tidal.Stability
