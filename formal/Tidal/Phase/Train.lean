import Tidal.Phase.Budget

open Set Filter Topology BianchiIX
namespace Tidal.Shadow
noncomputable section
open Turn Real

/-! Sharp phase and clock estimates starting directly from a radial orbit.
Only polynomial lower bounds and a weak bound on H/n are needed here. -/

structure Train where
  o : Orbit
  z : ℕ → ℝ
  chain : ∀ i, o.Crossing (z i) (z (i+1))

namespace Train
variable (a : Train)

def T (i : ℕ) := a.o.T (a.z i)
def H (i : ℕ) := a.o.h (a.z i)
def v (i : ℕ) := |a.o.p (a.z i)|
def r (i : ℕ) := phaseR (a.H i) (a.v i)
def d (i : ℕ) := a.o.amp (a.z i)

theorem starts (i : ℕ) : a.o.a ≤ a.z i := (a.chain i).start

theorem vpos (i : ℕ) : 0 < a.v i :=
  abs_pos.mpr (a.o.simple (a.starts i) (a.chain i).left)

theorem vlt (i : ℕ) : a.v i < a.H i := a.o.p_lt (a.starts i)

theorem observed (i : ℕ) : a.r i ∈ Ioo (0:ℝ) 1 :=
  ⟨(phase_eq (a.vpos i) (a.vlt i)).1,(phase_eq (a.vpos i) (a.vlt i)).2.1⟩

theorem d_eq (i : ℕ) : a.d i = (a.v i / exp (-a.T i))^2 := by
  rw [d,T,a.o.area_eq (a.starts i),a.o.amp_eq (a.starts i),(a.chain i).left]
  simp [v,div_pow]

theorem result (i : ℕ) (hd : 1 ≤ a.d i) :
    Result (a.H i) (a.H (i+1)) (a.v i) (a.v (i+1)) (a.d i) := (a.chain i).bound hd

theorem diverges : Tendsto a.T atTop atTop :=
  a.o.T_atTop.comp (Orbit.sequence_atTop a.chain)

theorem time_mono : StrictMono a.T :=
  strictMono_nat_of_lt_succ fun i =>
    a.o.T_strict (a.starts i) (a.starts (i+1)) (a.chain i).ordered

/-- Consequences of the section and lapse exclusions, with deliberately
weak powers: neither the twist phase nor the bit threshold occurs. -/
structure Good (C : ℝ) : Prop where
  energy : ∀ i, a.T i*a.H i ≤ C
  speed : ∀ i, 1 ≤ a.v i * a.T i^2
  gap : ∀ i, 1 ≤ (1-a.r i)*a.T i
  lapse : ∀ x, a.z 0 ≤ x → 8*a.o.h x ≤ a.o.T x*a.o.n x

theorem tall {i : ℕ} (ht : 0 ≤ a.T i) (hv : 1 ≤ a.v i * a.T i^2)
    (hb : a.T i^2 < exp (a.T i/2)) :
    1 ≤ a.d i ∧ ∃ x ∈ Ioo (a.z i) (a.z (i+1)), a.T i/2 ≤ |a.o.s x| := by
  have hp := a.vpos i
  have hs : 1 ≤ a.v i * exp (a.T i/2) :=
    hv.trans (mul_le_mul_of_nonneg_left hb.le hp.le)
  have h : exp (a.T i/2) ≤ a.v i / exp (-a.T i) := by
    rw [exp_neg,div_inv_eq_mul,show exp (a.T i) = exp (a.T i/2)*exp (a.T i/2) by
      rw [← exp_add]; congr 1; ring]
    linarith only [mul_le_mul_of_nonneg_right hs (exp_pos (a.T i/2)).le]
  have hd : exp (a.T i/2)^2 ≤ a.d i := by
    rw [a.d_eq]
    exact pow_le_pow_left₀ (exp_pos _).le h 2
  refine ⟨le_trans (one_le_pow₀ (one_le_exp (by positivity))) hd, ?_⟩
  obtain ⟨x,⟨hx,hx'⟩,_⟩ := (a.chain i).turn
  refine ⟨x,hx,?_⟩
  have hu := hd.trans (a.o.amp_le (a.starts i) hx.1.le)
  rw [a.o.amp_eq ((a.starts i).trans hx.1.le), hx',zero_div, zero_pow (by decide : 2 ≠ 0),
    zero_add, ← sq_abs (sinh _), abs_sinh] at hu
  have he := le_of_sq_le_sq hu (sinh_nonneg_iff.mpr (abs_nonneg _))
  rw [← exp_le_exp]
  exact he.trans (by rw [← sinh_add_cosh]; linarith [cosh_pos |a.o.s x|])

variable {a} {C : ℝ}

theorem Good.spacing (g : a.Good C) (i : ℕ) (ht : 2 ≤ a.T i)
    (hb : a.T i^2 < exp (a.T i/2)) : a.T i+1 ≤ a.T (i+1) := by
  obtain ⟨x,hx,he⟩ := (a.tall (by linarith : 0 ≤ a.T i) (g.speed _) hb).2
  by_contra! h
  let L := (a.T i+1)/8
  have hl : 0 < L := by unfold L; linarith
  have hu : a.o.T x ≤ a.T (i+1) := a.o.T_le ((a.starts i).trans hx.1.le) hx.2.le
  have hz : StrictMono a.z := strictMono_nat_of_lt_succ fun k => (a.chain k).ordered
  have bound (y : ℝ) (hy : y ∈ Icc (a.z i) x) :
      |a.o.p y| ≤ L*a.o.n y := by
    have hh := (a.starts i).trans hy.1
    have hy' := a.o.T_le hh hy.2
    unfold L
    linarith only [a.o.p_lt hh, g.lapse y ((hz.monotone (Nat.zero_le i)).trans hy.1),
      mul_le_mul_of_nonneg_right (hy'.trans (hu.trans h.le)) (a.o.npos hh).le]
  have hp := deriv_compare (f := a.o.s) (g := fun y => L*a.o.T y) hx.1.le fun y hy => by
    have ht' := (a.starts i).trans hy.1
    exact ⟨_,_, (a.o.flow _ ht').hs,(a.o.dT ht').const_mul L,(abs_le.mp (bound y hy)).2⟩
  have hn := deriv_compare (f := fun y => -a.o.s y) (g := fun y => L*a.o.T y) hx.1.le fun y hy => by
    have ht' := (a.starts i).trans hy.1
    exact ⟨_,_, (a.o.flow _ ht').hs.neg,(a.o.dT ht').const_mul L,
      neg_le.mp (abs_le.mp (bound y hy)).1⟩
  rw [(a.chain i).left] at hp hn
  have hh : a.o.T x < a.o.T (a.z i)+1 := hu.trans_lt h
  have hi : |a.o.s x| ≤ L := by
    rw [abs_le]
    constructor <;> linarith only [hp,hn, mul_lt_mul_of_pos_left hh hl]
  unfold L at hi
  linarith

/-- All size requirements depend only on the common energy bound and
on how much of the exponent two is to be retained. -/
def Large (C α t : ℝ) :=
  2 ≤ t ∧ 3*C ≤ t ∧ t^2 < exp (t/2) ∧ 336*t^8 < exp ((2-α)*t) ∧ 2*t^2 < exp (α*t)

theorem large_enough {α : ℝ} (ha : 1 ≤ α) (ha' : α < 2) (C : ℝ) :
    ∀ᶠ A : ℝ in atTop, ∀ t ≥ A, Large C α t := by
  have hh : ∀ᶠ t : ℝ in atTop, Large C α t := by
    filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (3*C),
      dominates (by norm_num : (0:ℝ)<1/2) 2 1,
      dominates (sub_pos.mpr ha') 8 336, dominates (by linarith : 0 < α) 2 2]
      with t ht ht' h1 h2 h3
    exact ⟨ht,ht',by simpa [div_eq_mul_inv,mul_comm] using h1,h2,h3⟩
  obtain ⟨b,hb⟩ := eventually_atTop.1 hh
  filter_upwards [eventually_ge_atTop b] with A hA t ht using hb t (hA.trans ht)

theorem Good.time_upper (g : a.Good C) (i : ℕ)
    (ht : 2 ≤ a.T i) (hc : 3*C ≤ a.T i) (hd : 1 ≤ a.d i) :
    a.T (i+1) ≤ a.T i^3 := by
  have hm := a.time_mono (Nat.lt_succ_self i)
  have h1 := (energy_step (a.vpos i) (a.vlt i) (a.vlt (i+1)) (a.result i hd)
    (Ioo_subset_Icc_self (a.observed i))).1
  rw [le_div_iff₀ ((a.vpos i).trans (a.vlt i))] at h1
  have h2 : 1 ≤ 3*a.H (i+1)*a.T i^2 := (g.speed i).trans
    (mul_le_mul_of_nonneg_right (by linarith [a.vlt i]) (sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ a.T (i+1) by linarith),
    mul_le_mul_of_nonneg_right (show 3*(a.T (i+1)*a.H (i+1)) ≤ a.T i by
      linarith only [g.energy (i+1),hc]) (sq_nonneg (a.T i))]

def B (a : Train) (α : ℝ) (i : ℕ) := budget α (a.T i)

theorem Bpos (α : ℝ) (i : ℕ) : 0 < a.B α i := exp_pos _

structure Late (a : Train) (C α : ℝ) : Prop extends a.Good C where
  rate : 1 ≤ α
  large : ∀ t ≥ a.T 0, Large C α t

variable {α : ℝ}

theorem Late.sizes (h : a.Late C α) (i : ℕ) : Large C α (a.T i) :=
  h.large _ (a.time_mono.monotone (Nat.zero_le i))

theorem Late.h_le (h : a.Late C α) (i : ℕ) : a.H i ≤ 1 := by
  obtain ⟨ht,hc,_⟩ := h.sizes i
  apply le_of_mul_le_mul_left _ (show 0 < a.T i by linarith)
  linarith only [h.energy i,ht,hc]

theorem Late.bound (h : a.Late C α) (i : ℕ) :
    Result (a.H i) (a.H (i+1)) (a.v i) (a.v (i+1)) (a.d i) := by
  obtain ⟨ht,_,hb,_⟩ := h.sizes i
  exact a.result i (a.tall (by linarith) (h.speed i) hb).1

theorem Late.weights (h : a.Late C α) (i : ℕ) :
    |defect a.r i| ≤ a.B α i/2 ∧
    12*(a.H (i+1)-a.H i+(a.v i+a.v (i+1))/2)/a.H i ≤ a.B α i := by
  obtain ⟨ht,hc,hb,hs,_⟩ := h.sizes i
  have hd := (a.tall (by linarith) (h.speed i) hb).1
  have he : 1 ≤ (1-a.r (i+1))*a.T i^3 :=
    (h.gap (i+1)).trans (mul_le_mul_of_nonneg_left (h.time_upper i ht hc hd)
      (sub_nonneg.mpr (a.observed _).2.le))
  exact weighted (a.vpos i) (a.vlt i) (a.vpos (i+1)) (a.vlt (i+1)) hd (Bpos _ _)
    (h.bound _) (budget_cost (by linarith) (a.vpos i) ((a.vlt i).le.trans (h.h_le i))
      (a.d_eq _) (h.speed _) he hs)

theorem Late.half (h : a.Late C α) (i : ℕ) : a.B α (i+1) ≤ a.B α i / 2 := by
  obtain ⟨ht,_,hb,_⟩ := h.sizes i
  exact budget_half h.rate (h.spacing i ht hb)

theorem Late.cost (h : a.Late C α) (i : ℕ) :
    |defect a.r i| + a.B α (i+1) ≤ a.B α i := by
  linarith only [(h.weights i).1,h.half i]

theorem Late.small (h : a.Late C α) (i : ℕ) :
    a.B α i < min (a.r i) (1-a.r i) := by
  obtain ⟨ht,_,_,_,he⟩ := h.sizes i
  have hp : 0 < a.T i := by linarith
  have hr := a.observed i
  have hv : a.v i ≤ 2*a.r i := by
    have hu : 2*a.H i*a.r i = a.v i*(1+a.r i^2) := (phase_eq (a.vpos i) (a.vlt i)).2.2
    linarith only [hu,mul_nonneg (a.vpos i).le (sq_nonneg (a.r i)),
      mul_le_mul_of_nonneg_right (h.h_le i) hr.1.le]
  have hu : a.B α i < 1/(2*a.T i^2) := by
    rw [B,budget,exp_neg,inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by positivity) he
  apply lt_of_lt_of_le hu
  rw [le_min_iff, div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · linarith only [h.speed i, mul_le_mul_of_nonneg_right hv (sq_nonneg (a.T i))]
  · linarith only [h.gap i, mul_le_mul_of_nonneg_left (show a.T i ≤ 2*a.T i^2 by nlinarith)
      (sub_nonneg.mpr hr.2.le)]

theorem Late.regular (h : a.Late C α) : Regular a.r :=
  Shadow.regular a.observed (fun _ => (Bpos _ _).le) h.cost h.small

theorem Late.shadow (h : a.Late C α) (i : ℕ) :
    |phase a.r i - a.r i| ≤ exp (-(α*a.T i)) :=
  error (E := a.B α) a.observed (fun _ => (Bpos _ _).le) h.cost i

theorem Late.clock (h : a.Late C α) (i k : ℕ) :
    |log (a.H (h.regular.enter i k)) - log (a.H i) +
      2*log (gaussDenoms (h.regular.digits i) k).1| ≤ 18*a.B α i + 3*log 2 := by
  apply h.regular.clock_Q (B := fun j => 18*a.B α j) _ i k
    (show 0 ≤ 18*a.B α (h.regular.enter i k) by have := Bpos (a := a) α (h.regular.enter i k); positivity)
  intro j
  have hu := (energy_step (a.vpos j) (a.vlt j) (a.vlt (j+1)) (h.bound j) (closed a.r j)).2
  refine hu.trans ?_
  have hs : |phase a.r j - phaseR (a.H j) (a.v j)| ≤ a.B α j := h.shadow j
  linarith only [hs,(h.weights j).2,h.half j]

end Train

end
end Tidal.Shadow
