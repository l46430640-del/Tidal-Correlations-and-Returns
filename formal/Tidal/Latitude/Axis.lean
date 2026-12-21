import Tidal.Latitude.Decode
import Tidal.Polarity.Dynamics
import Tidal.Passage.Level

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Latitude
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}

variable {b c : Bool} {o : Orbit}

def sign (c : Bool) : ℝ := if c then 1 else -1
def angle (c : Bool) : ℝ := if c then 0 else π
def Pole (c : Bool) (θ : ℝ) := sin θ = 0 ∧ cos θ = sign c

theorem at_pole (c : Bool) : Pole c (angle c) := by cases c <;> simp [Pole,angle,sign]

theorem sign_eq (b c : Bool) : sign b = sign c ↔ b = c := by
  cases b <;> cases c <;> norm_num [sign]

def first (a : Train) := decide (dir a 0 = 1)
def position (a : Train) (i : ℕ) := Polarity.side (first a) i
def direction (a : Train) (i : ℕ) := angle (position a i)

theorem oriented (a : Train) (i : ℕ) : sign (position a i) = dir a i := by
  induction i with
  | zero =>
    rcases (orientation a 0).1 with h|h <;>
      norm_num [position,Polarity.side_zero,sign,first,h]
  | succ i ih =>
    rw [Pulse.flip,← ih,position,Polarity.side_add,Polarity.side_one]
    unfold position
    cases Polarity.side (first a) i <;> simp [sign]

theorem pole_level (h : Pole c θ) (o : Orbit) (t : ℝ) :
    log (U o t θ) = sign c*o.s t/2 := by
  have hh : cone (o.s t) θ = exp (-(sign c*o.s t)) := by
    rw [cone,h.2]
    cases c
    · simp [sign,sub_eq_add_neg,cosh_add_sinh]
    simp [sign,cosh_sub_sinh]
  rw [U,one_div,log_inv,root,hh,log_sqrt (exp_pos _).le,log_exp]
  ring

def height (c : Bool) (L : ℝ) := sign c*(2*log L)

theorem fixed (h : Pole c θ) (o : Orbit) (t : ℝ) {L : ℝ} (hl : 0 < L) :
    U o t θ = L ↔ o.s t = height c L := by
  rw [← (log_injOn_pos.eq_iff (U_pos o t θ) hl),pole_level h,height]
  cases c <;> simp only [sign,if_true,if_false,Bool.false_eq_true] <;>
    constructor <;> intro he <;> linarith

/-- Upward in the direction of increasing area time. -/
def Up (o : Orbit) (θ t L : ℝ) :=
  U o t θ = L ∧ 0 < deriv (fun y => U o y θ) t

theorem upward (h : Pole c θ) (ht : o.a ≤ t) :
    0 < deriv (fun y => U o y θ) t ↔ 0 < sign c*o.p t := by
  rw [(du ht θ).deriv,mul_pos_iff_of_pos_right (U_pos ..)]
  change 0 < -o.p t*tilt (o.s t) θ/2 ↔ _
  rw [(tilt_axis h.1 _).1,h.2,neg_mul_neg,mul_comm,div_pos_iff_of_pos_right two_pos]

theorem identifies (h : Pole c θ) (ht : t ∈ arc a i) {L : ℝ} (hl : 0 < L)
    (hu : Up a.o θ t L) : position a i = c ∧ a.o.s t = height c L := by
  have hs := (upward h (active ht)).mp hu.2
  refine ⟨(sign_eq _ _).mp ?_,(fixed h _ _ hl).mp hu.1⟩
  rw [oriented]
  have he := speed ht
  rcases (orientation a i).1 with hh|hh <;> cases c <;>
    simp only [hh,sign,Bool.false_eq_true,if_true,if_false] at hs he ⊢ <;> linarith

theorem rises (h : Pole c θ) {L : ℝ} (hl : 0 < L) (ht : Passage.Site a i t)
    (he : position a i = c) (hs : a.o.s t = height c L) : Up a.o θ t L := by
  refine ⟨(fixed h _ _ hl).mpr hs,(upward h ht.active).mpr ?_⟩
  rw [← he,oriented,ht.sign]
  exact abs_pos.mpr ht.nz

end
end Tidal.Latitude
