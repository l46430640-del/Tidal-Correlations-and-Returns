import Tidal.Domain.Cone

open Set Filter Topology Real
namespace Tidal.Domain
noncomputable section
open Turn Tidal.Frame Tidal.Data
open scoped Classical ContDiff

/-! A polynomial diagonal system, with time T and angle x.
The first six components are 1/n, phi, w+y, w-y, u+z, u-z.
The last four reconstruct the metric: 1/Y, Q, A1, A2. -/

abbrev Cell := Fin 10 → ℝ

def pack (m φ w u y z f q a b : ℝ) : Cell :=
  ![m,φ,w+y,w-y,u+z,u-z,f,q,a,b]

def speed : Cell := ![0,0,-1,1,-1,1,0,0,0,0]

theorem speed_le (i : Fin 10) : |speed i| ≤ 1 := by fin_cases i <;> norm_num [speed]

def reaction (R : ℝ) (b : Cell) : Cell :=
  let μ := b 0
  let φ := b 1
  let d := φ*μ^2/2
  let w := (b 2+b 3)/2
  let y := (b 2-b 3)/2
  let u := (b 4+b 5)/2
  let z := (b 4-b 5)/2
  pack (d*μ) ((2-(w^2+y^2+u^2+z^2)/2-d)*φ)
    (d*w+u^2-z^2) (d*u-(1+w)*u+y*z)
    (d*y-y) (d*z+w*z-y*u)
    (-w*b 6) (R*b 6*u) (-b 7*φ*μ) (φ*μ)

def encode (b : Rates) (φ f q a a' : ℝ) :=
  pack (1/b.n) φ (2*b.w/b.n) (2*b.v/b.n) (2*b.g/b.n) (2*b.z/b.n) f q a a'

def initial (u : Flux.Base) (c l r ε x : ℝ) :=
  encode (start u l r ε x) (exp (u 2)) 1 (Q u c x) 0 0

def radial (o : Orbit) (c : ℝ) (p : ℝ × ℝ) : Cell :=
  encode (pose o p.1 p.2).rates (o.φ p.1) (Frame.cone (o.s p.1) p.2)
    (shear o c p.1 p.2) (A₁ o c p.1 p.2) (A₂ o p.1)

/-- The area-gauge equations along arbitrary paths, so the global
input has no reference to any of the radial solutions. -/
structure Solution (A : ℝ) where
  field : ℝ × ℝ → Cell
  grad : ℝ × ℝ → Cell
  cont : ContinuousOn field {p | A ≤ p.1}
  cont_grad : ContinuousOn grad {p | A ≤ p.1}
  flow : ∀ {t a b : ℝ} {T θ : ℝ → ℝ}, A ≤ T t →
    HasDerivAt T a t → HasDerivAt θ b t → ∀ i,
    let p := (T t,θ t)
    let R := exp (-(T t))
    HasDerivAt (fun s => field (T s,θ s) i)
      (a*reaction R (field p) i+(b-a*R*speed i*field p 0)*grad p i) t

def pull {A : ℝ} (z : Solution A) (o : Orbit) (p : ℝ × ℝ) :=
  z.field (o.T p.1,p.2)

/-- The radial characteristic through a point generally has a
different speed from the corresponding characteristic of z. -/
abbrev Input := ℝ × ℝ × Cell × Cell

def evaluate (w : Input) : Cell :=
  let n := w.1
  let R := w.2.1
  let g := w.2.2.1
  let b := w.2.2.2
  fun i => n*reaction R b i+(speed i*R-n*R*speed i*b 0)*g i

theorem smooth : ContDiff ℝ 1 evaluate := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [evaluate,reaction,pack] <;> fun_prop

def data {A : ℝ} (z : Solution A) (o : Orbit) (f : ℝ × ℝ → Cell) (p : ℝ × ℝ) : Input :=
  (o.n p.1,o.R p.1,z.grad (o.T p.1,p.2),f p)

variable {o : Orbit} {A t x : ℝ} {z : Solution A} {p : ℝ × ℝ}

theorem path_time (hA : A ≤ o.T o.a) (hp : o.a ≤ p.1) : A ≤ o.T p.1 :=
  hA.trans (o.T_le le_rfl hp)

theorem pair_cont (o : Orbit) (t x : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => (o.T p.1,p.2)) (coneAt o t x) := by
  have hc : ContinuousOn o.T (Ici o.a) := fun _ ht => (o.dT ht).continuousAt.continuousWithinAt
  exact (hc.comp continuous_fst.continuousOn (fun _ hp => hp.1.1)).prodMk continuous_snd.continuousOn

theorem pull_cont (hA : A ≤ o.T o.a) :
    ContinuousOn (pull z o) (coneAt o t x) :=
  z.cont.comp (pair_cont o t x) (fun _ hp => path_time hA hp.1.1)

theorem data_cont {f : ℝ × ℝ → Cell} (hA : A ≤ o.T o.a) (hf : ContinuousOn f (coneAt o t x)) :
    ContinuousOn (data z o f) (coneAt o t x) := by
  have hn : ContinuousOn o.n (Ici o.a) :=
    fun _ ht => (o.flow _ ht).hn.continuousAt.continuousWithinAt
  have hr : ContinuousOn o.R (Ici o.a) :=
    fun _ ht => (o.flow _ ht).hR.continuousAt.continuousWithinAt
  exact (hn.comp continuous_fst.continuousOn (fun _ hp => hp.1.1)).prodMk
    ((hr.comp continuous_fst.continuousOn (fun _ hp => hp.1.1)).prodMk
      ((z.cont_grad.comp (pair_cont o t x) (fun _ hp => path_time hA hp.1.1)).prodMk hf))

theorem pull_diff (hA : A ≤ o.T o.a) (hp : o.a ≤ p.1) (i : Fin 10) :
    HasDerivAt (fun s => pull z o (s,ray o (speed i) p.1 p.2 s) i)
      (evaluate (data z o (pull z o) p) i) p.1 := by
  have hd := z.flow (path_time hA hp) (o.dT hp) (tangent hp (speed i) p.1 p.2) i
  dsimp only at hd
  rw [at_tip,o.area_eq hp] at hd
  exact hd

theorem data_dist (z : Solution A) (o : Orbit) (p : ℝ × ℝ) (f g : ℝ × ℝ → Cell) :
    ‖data z o f p-data z o g p‖ = ‖f p-g p‖ := by
  simp [data,Prod.norm_def]

def Tracks (o : Orbit) (f : ℝ × ℝ → Cell) :=
  ∀ p : ℝ × ℝ, o.a ≤ p.1 → ∀ i : Fin 10,
    HasDerivAt (fun s => f (s,ray o (speed i) p.1 p.2 s) i)
      (o.n p.1*reaction (o.R p.1) (f p) i) p.1

theorem uniqueness (hq : SpeedOn o t) (hA : A ≤ o.T o.a) (ht : o.a ≤ t)
    {f : ℝ × ℝ → Cell} (hc : ContinuousOn f (coneAt o t x)) (hm : Tracks o f)
    (hn : ∀ p ∈ coneAt o t x, o.n p.1*f p 0 = 1)
    (hi : ∀ p ∈ coneAt o t x, p.1 = o.a → pull z o p = f p) :
    pull z o (t,x) = f (t,x) := by
  obtain ⟨L,hL,hb⟩ := finite_lip smooth
    (data_cont (z := z) hA (pull_cont (z := z) hA)) (data_cont (z := z) hA hc)
  refine sub_eq_zero.mp (zero (D := pull z o-f) hq ht speed_le
    ((pull_cont hA).sub hc) (fun p hp he => sub_eq_zero.mpr (hi p hp he)) hL ?_)
  intro p hp i
  have hs := hp.1.1
  have h := (pull_diff (z := z) hA hs i).sub (hm p hs i)
  have he : evaluate (data z o f p) i = o.n p.1*reaction (o.R p.1) (f p) i := by
    simp only [evaluate,data]
    rw [show speed i*o.R p.1-o.n p.1*o.R p.1*speed i*f p 0 = 0 by
      linear_combination -o.R p.1*speed i*hn p hp,zero_mul,add_zero]
  rw [← he] at h
  refine ⟨_,h,?_⟩
  have hu := hb p hp
  rw [data_dist] at hu
  exact (show ‖(evaluate (data z o (pull z o) p)-evaluate (data z o f p)) i‖ ≤ _
    from norm_le_pi_norm _ i).trans hu

end
end Tidal.Domain
