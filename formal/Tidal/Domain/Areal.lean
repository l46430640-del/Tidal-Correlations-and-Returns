import Tidal.Domain.Polar

open Set Filter Topology Real
namespace Tidal.Domain
noncomputable section
open Turn Tidal.Frame Tidal.Data
open scoped Classical ContDiff

/-! Interface to the published global areal existence theorem.
Use K = 1, positive constant phi, Y initially 1, A initially 0.
P,V are n times the two polarization velocities. In this gauge
the sole momentum constraint is Q' V = 2 R n'. A nonconstant Q
excludes the vanishing wave energy case. -/

open Flux Selection Shadow

def source (φ : ℝ) (n Q P V : ℝ → ℝ) (x : ℝ) :=
  pack (1/n x) φ (P x/n x) (V x/n x) 0 (deriv Q x/n x) 1 (Q x) 0 0

def circle (f : ℝ → ℝ) :=
  ContDiff ℝ ∞ f ∧ Function.Periodic f (2*π)

structure Compatible (A φ : ℝ) (n Q P V : ℝ → ℝ) : Prop where
  twist : 0 < φ
  positive : ∀ x, 0 < n x
  density : circle n
  shear : circle Q
  first : circle P
  second : circle V
  nonflat : ∃ x, deriv Q x ≠ 0
  momentum : ∀ x, deriv Q x*V x = 2*exp (-A)*deriv n x

def Global {A : ℝ} (z : Solution A) (b : ℝ → Cell) :=
  (∀ x, z.field (A,x) = b x) ∧
  (∀ p : ℝ × ℝ, A ≤ p.1 → 0 < z.field p 0 ∧ 0 < z.field p 1 ∧ 0 < z.field p 6) ∧
  (∀ t, A ≤ t → Function.Periodic (fun x => z.field (t,x)) (2*π)) ∧
  ContDiffOn ℝ ∞ z.field {p | A ≤ p.1}

/-- Internal form of the existence assertion, proved from the
original Cauchy problem in Tidal.Weaver.Areal. The comparison
argument requires neither global uniqueness nor a domain of
dependence assumption. -/
def ArealExistence :=
  ∀ A φ n Q P V, Compatible A φ n Q P V →
    ∃ z : Solution A, Global z (source φ n Q P V)

variable {C σ l r ε δ d t x c : ℝ} {u : Base} {a : Train} {z : Solution (u 0)}

theorem compatible (hr : 0 < r) (hp : u 1 ≠ 0) (c l ε : ℝ) :
    Compatible (u 0) (exp (u 2)) (density l r ε) (Q u c) (P u)
      (cross (area u) (u 1) l r ε) := by
  have hh : ContDiff ℝ ∞ (fun x : ℝ => (ε,x)) := by fun_prop
  refine ⟨exp_pos _,density_pos l r ε,⟨(smooth_density l r).comp hh,density_periodic l r ε⟩,
    ⟨?_,fun x => by simp [Q,cos_add_two_pi]⟩,⟨?_,fun x => by simp [P,cos_add_two_pi]⟩,
    ⟨(smooth_cross hr (area u) (u 1) l).comp hh,cross_periodic _ _ l r ε⟩,⟨π/2,?_⟩,?_⟩
  · unfold Q; fun_prop
  · unfold P; fun_prop
  · rw [(gradQ ..).deriv,F,sin_pi_div_two,mul_one]; exact hp
  · intro x
    rw [(gradQ ..).deriv]
    exact product hr hp _ _ _ _

theorem start_eq (u : Base) (c l r ε : ℝ) :
    initial u c l r ε =
    source (exp (u 2)) (density l r ε) (Q u c) (P u) (cross (area u) (u 1) l r ε) := by
  funext x
  simp only [initial,encode,start,source,(gradQ u c x).deriv]
  ring_nf

theorem solve (exists_global : ArealExistence) (h : Setup δ d C σ u)
    (hl : l ∈ selected C σ u) (c ε : ℝ) :
    ∃ z : Solution (u 0), Global z (initial u c l (margin d) ε) := by
  rw [start_eq]
  exact exists_global _ _ _ _ _ _ (compatible h.arcs.buffer (nonzero hl) c l ε)

theorem launch_T (ha : Launch a (datum u l)) : a.o.T a.o.a = u 0 := by
  have he := ha.T_eq
  rw [datum_eq,Train.T,ha.zero] at he
  rw [ha.start]
  exact he

theorem matching {q : ℝ} (ha : Launch a (datum u q))
    (hm : Matches a.o u c l r ε x) :
    radial a.o c (a.o.a,x) = initial u c l r ε x := by
  have h := Data.initial ha
  have he := connection_zero a.o c x
  simp only [radial,ha.start,hm.2.2.1,h.φ,h.s,Frame.cone,cosh_zero,sinh_zero,
    mul_zero,sub_zero,shear,h.p,sub_self,add_zero]
  rw [ha.start] at he
  rw [he.1,he.2]
  rfl

theorem finite_agreement {q β : ℝ} (hβ : |β| = 1) (ha : Launch a (datum u q)) (ht : a.o.a ≤ t)
    (hq : SpeedOn a.o t) (hz : Global z (initial u c l r ε))
    (hi : ∀ x, strip a.o β r a.o.a x → Matches a.o u c l r ε x)
    (hx : strip a.o β r t x) : z.field (a.o.T t,x) = radial a.o c (t,x) := by
  apply uniqueness (z := z) hq (launch_T ha).ge ht (radial_cont a.o c t x) (radial_track a.o c)
  · intro p hp
    have hn := a.o.npos hp.1.1
    change a.o.n p.1*(1/a.o.n p.1) = 1
    field_simp
  · rintro ⟨s,y⟩ hp he
    change s = a.o.a at he
    subst s
    rw [pull,launch_T ha,hz.1,matching ha (hi _ (cone_subset hβ hx hp))]

theorem agreement {q β : ℝ} (hβ : |β| = 1) (ha : Launch a (datum u q)) (ht : a.o.a ≤ t)
    (hq : Tail a.o C) (hz : Global z (initial u c l r ε))
    (hi : ∀ x, strip a.o β r a.o.a x → Matches a.o u c l r ε x)
    (hx : strip a.o β r t x) : z.field (a.o.T t,x) = radial a.o c (t,x) :=
  finite_agreement hβ ha ht (hq.speedOn _) hz hi hx

theorem left {θ : ℝ → ℝ} (h : Setup δ d C σ u) (hz : Global z (initial u c l (margin d) ε))
    (hl : l ∈ selected C σ u) (ha : Launch a (datum u l))
    (hθ : θ a.o.a ∈ first d) (hp : Path a.o θ) (ht : a.o.a ≤ t) :
    z.field (a.o.T t,θ t) = radial a.o c (t,θ t) :=
  agreement (by simp : |(1:ℝ)| = 1) ha ht (tail h.family hl ha) hz
    (fun _ hx => cover_left h.arcs.buffer ha hx c ε) (h.left ha hθ hp ht).2

theorem right {θ : ℝ → ℝ} (h : Setup δ d C σ u) (hz : Global z (initial u c l (margin d) ε))
    (hl : l+ε ∈ selected C σ u) (ha : Launch a (datum u (l+ε)))
    (hθ : θ a.o.a ∈ second d) (hp : Path a.o θ) (ht : a.o.a ≤ t) :
    z.field (a.o.T t,θ t) = radial a.o c (t,θ t) :=
  agreement (by simp : |(-1:ℝ)| = 1) ha ht (tail h.family hl ha) hz
    (fun _ hx => cover_right h.arcs.buffer ha hx c) (h.right ha hθ hp ht).2

end
end Tidal.Domain
