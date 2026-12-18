import Tidal.Symmetry.Killing

open Set Filter Topology Real
namespace Tidal.Symmetry
noncomputable section
open Tidal.Frame Tidal.Vacuum Tidal.Weaver
open Axis
open scoped ContDiff Classical

/-! The perturbation amplitude and the initial derivative of the length
are read from the Gram matrix of the actual Killing fields. -/

variable {g : Weaver.Metric} {u : Flux.Base} {c l r ε : ℝ}

def size (g : Weaver.Metric) (p : Point) :=
  let v := field g 1 0 p
  let w := field g 0 1 p
  √(Frame.inner v v * Frame.inner w w - Frame.inner v w ^ 2)

def length (g : Weaver.Metric) (p : Point) :=
  √(Frame.inner (field g 1 0 p) (field g 1 0 p))

theorem length_eq (g : Weaver.Metric) : length g = U g := by
  funext p
  simp [length,orbit_norm,sqrt_sq (Upos g p).le]

theorem size_eq (g : Weaver.Metric) (p : Point) (hp : 0 < p.1) : size g p = p.1 := by
  dsimp only [size]
  rw [cell,Real.sqrt_sq hp.le]

/-- A curve tangent to the future unit normal at s=0. -/
def normal (g : Weaver.Metric) (A x s : ℝ) :=
  radius (A-s/N g (radius (A,x)),x)

def expansion (g : Weaver.Metric) (A x : ℝ) :=
  deriv (fun s => log (size g (normal g A x s))) 0

theorem area_derivative (g : Weaver.Metric) (A x : ℝ) :
    HasDerivAt (fun s => log (size g (normal g A x s))) (1/N g (radius (A,x))) 0 := by
  have he (s : ℝ) : log (size g (normal g A x s)) = s/N g (radius (A,x))-A := by
    rw [normal,size_eq _ _ (radius_pos _)]
    exact (log_exp _).trans (neg_sub ..)
  simp only [he]
  exact ((hasDerivAt_id' (0:ℝ)).div_const _).sub_const _

variable (z : World u c l r ε)

theorem area_rate (x : ℝ) : expansion z.g (u 0) x = Data.expansion u l r ε x := by
  rw [expansion,(area_derivative ..).deriv,Data.area_rate]
  change 1/N z.g (Data.area u,x) = _
  rw [z.data.lapse z.regular,one_div,inv_div]

theorem normal_rate (x : ℝ) :
    HasDerivAt (fun s => length z.g (normal z.g (u 0) x s))
      (second z.g (Data.area u,x) 0 0) 0 := by
  let a := N z.g (radius (u 0,x))
  have ha : 0 < a := Npos _ (radius_pos _)
  have hT := (((hasDerivAt_id' (0:ℝ)).div_const a).const_sub (u 0))
  have h := z.data.length_derivative z.regular (by simp) hT (hasDerivAt_const (0:ℝ) x)
  rw [length_eq,z.data.second_eq z.regular,Data.generator]
  change HasDerivAt _ (N z.g (Data.area u,x) * -(1/a) * _) 0 at h
  change HasDerivAt _ (a * -(1/a) * _) 0 at h
  rw [mul_neg,mul_one_div,div_self ha.ne',neg_mul,one_mul,← neg_div] at h
  exact h

theorem along {T ξ η θ τ : ℝ → ℝ} {v : ℝ → Particle.Velocity} {t : ℝ}
    (hf : FallAt z.g T ξ η θ τ v t) (ht : T t = u 0) :
    0 < deriv τ t ∧
    deriv (fun s => length z.g (radius (T s,θ s))) t / deriv τ t =
      (v t).G * (Data.P u (θ t)/(2*Data.ell u)) := by
  obtain ⟨_,d,h,hp,_,hT,_,_,hx,hτ,he,_⟩ := hf
  have ho : N z.g (Data.area u,θ t)*d.o = h*(v t).G := by
    have ha := he O
    rw [ht] at ha
    exact ha
  rw [hτ.deriv,length_eq,(z.data.length_derivative z.regular ht hT hx).deriv,ho]
  exact ⟨hp,by field_simp⟩

end
end Tidal.Symmetry
