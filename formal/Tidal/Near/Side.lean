import Tidal.Near.Peak

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Pulse Shadow Tides Residue

/-! The two limiting profiles have constant reduced fields.
The three proper-time powers are obtained by dividing the three
exponential rates by the lapse rate. -/

inductive Side | incoming | outgoing

namespace Side

def sign (σ : Side) {K : Type} [One K] [Neg K] : K :=
  match σ with
  | incoming => -1
  | outgoing => 1

def target (σ : Side) {K : Type} [One K] [Sub K] (q : K) : K :=
  match σ with
  | incoming => q
  | outgoing => q-1

variable (σ : Side)

theorem cases_sign : (σ.sign : ℝ) = 1 ∨ (σ.sign : ℝ) = -1 := by cases σ <;> simp [sign]

def center (a : Train) (j : ℕ) := edgeAt a j σ.sign
def finalTilt (a : Train) (j : ℕ) := σ.sign*dir a j

theorem side (a : Train) (j : ℕ) :
    σ.finalTilt a j = 1 ∨ σ.finalTilt a j = -1 := by
  rcases σ.cases_sign with h|h <;> rcases (orientation a j).1 with hd|hd <;>
    simp [finalTilt,h,hd]

def endModel (a : Train) (j : ℕ) : Profile :=
  let v := σ.center a j
  let h := roots (x := origin a j) (sweep a j) (a.o.n v/a.o.h v)
  ⟨axis a j v,a.o.p (a.z j)/a.H j,σ.finalTilt a j,0,h.1,h.2,
    by rcases σ.side a j with hp|hp <;> norm_num [hp]⟩

theorem exponents (a : Train) (j : ℕ) :
    let m := σ.endModel a j
    let x := origin a j
    (m.N = x.α ∨ m.N = x.β) ∧ m.P*m.h/2 = σ.sign*x.k := by
  refine ⟨(choices _ _).1,?_⟩
  have h := (orientation a j).2.1
  dsimp only [endModel,finalTilt,Core.k,origin]
  change dir a j*a.o.p (a.z j) = |a.o.p (a.z j)| at h
  rw [← h]
  ring

theorem constant {m : Profile} (h : m.z = 0) (u : ℝ) : m.state u = seed m := by
  have hh : m.h^2 = 1 := by simpa [h] using m.unit
  have hd : m.d u = m.h*m.c u := by
    rw [Profile.d,Profile.c]
    linear_combination -sinh (m.P*u)*hh
  simp [Profile.state,seed,Profile.h₁,Profile.z₁,h,hd,(m.positive u).ne']

theorem scales {m : Profile} (h : m.z = 0) (u : ℝ) :
    let y := m.P*m.h/2
    m.twist = 0 ∧ m.a u = exp (y*u) ∧ m.b m.N u = exp ((y-m.N)*u) ∧
    m.b (1-m.N) u = exp ((y-(1-m.N))*u) ∧ m.vol u = exp ((y-1)*u) := by
  have hh : m.h^2 = 1^2 := by simpa [h] using m.unit
  have hc : m.c u = exp (m.P*m.h*u) := by
    have h' : m.h = 1 ∨ m.h = -1 := by apply eq_or_eq_neg_of_sq_eq_sq; exact hh
    rcases h' with h'|h' <;>
      simp [Profile.c,h',cosh_add_sinh,← sub_eq_add_neg,cosh_sub_sinh]
  have ha : m.a u = exp (m.P*m.h/2*u) := by
    apply (sq_eq_sq₀ (m.apos u).le (exp_pos _).le).mp
    rw [m.asq,hc,sq,← exp_add]
    congr 1
    ring
  have hb (d : ℝ) : m.b d u = exp ((m.P*m.h/2-d)*u) := by
    rw [Profile.b,ha,← exp_add]
    congr 1
    ring
  exact ⟨by simp [Profile.twist,h],ha,hb _,hb _,hb _⟩

end Side

end
end Tidal.Zoom
