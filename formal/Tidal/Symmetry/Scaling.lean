import Tidal.Symmetry.Homothety

open Set Filter Topology Real
namespace Tidal.Symmetry
noncomputable section
open Tidal.Frame Tidal.Vacuum Tidal.Weaver
open Axis
open scoped ContDiff Classical

/-! Changing the twist does not change a direction in an orthonormal
frame. It multiplies the frequency scale by K and divides durations by
K, including the intervals in the geodesic equation. -/

variable {g : Weaver.Metric} {K : ℝ} {p : Point}

def covariant (g : Weaver.Metric) (K : ℝ) (p : Point) (a b : ℝ) (i k : Axis) :=
  (D g p i (fun q => field g a b q k) + contract fun j =>
    field g a b p j * gamma (coefficients g K p) i j k)/N g p

theorem fields (g : Weaver.Metric) (K a b : ℝ) : field (withTwist g K) a b = field g a b := by
  funext p i
  cases i <;> simp [field,eval,withTwist,Vacuum.U,Vacuum.V]

variable (hk : 0 < K)
include hk

theorem covariance (g : Weaver.Metric) (p : Point) (a b : ℝ) (i k : Axis) :
    covariant (withTwist g K) K p a b i k = K*nabla g p i (field g a b) k := by
  have h : D (withTwist g K) p i = D g p i := by cases i <;> rfl
  simp only [covariant,nabla,fields,unchanged g hk,h,lapse g hk,div_div_eq_mul_div]
  ring

theorem isometry (s : Cylinder g) (hp : 0 < p.1) (a b : ℝ) (i j : Axis) :
    let w := withTwist g K
    Frame.sign j * covariant w K p a b i j + Frame.sign i * covariant w K p a b j i = 0 := by
  simp only [covariance hk]
  linear_combination K * killing s hp a b i j

theorem magnitude (s : Cylinder g) (hp : 0 < p.1) (a b : ℝ) :
    let w := withTwist g K
    let v := field w 1 0 p
    let u := field w 0 1 p
    (v Axis.X*u Y-v Y*u Axis.X) *
      (covariant w K p a b O B + covariant w K p a b B O) = K*b := by
  simp only [fields,covariance hk,← mul_add]
  rw [mul_left_comm]
  exact congrArg (K*·) (twist s hp a b)

open Particle

def travel (g : Weaver.Metric) (K : ℝ) (T ξ η θ τ : ℝ → ℝ) (v : ℝ → Velocity) (t : ℝ) :=
  (v t).unit ∧ ∃ (d : Frame.Vector) (r : ℝ),
    let p := radius (T t,θ t)
    0 < r ∧ 0 < d.o ∧
    HasDerivAt T d.o t ∧ HasDerivAt ξ d.x t ∧ HasDerivAt η d.y t ∧ HasDerivAt θ d.b t ∧
    HasDerivAt τ r t ∧
    (∀ i, eval g p d i = r*(v t).atAxis i) ∧
    (∀ i, HasDerivAt (fun s => (v s).atAxis i)
      (r*acceleration (coefficients g K p) (v t) i/N g p) t)

theorem proper_scale {T ξ η θ τ : ℝ → ℝ} {v : ℝ → Velocity} {t : ℝ}
    (h : FallAt g T ξ η θ τ v t) :
    travel (withTwist g K) K T (fun t => ξ t/K) (fun t => η t/K) θ (fun t => τ t/K) v t := by
  obtain ⟨hv,d,r,hr,ho,hT,hξ,hη,hθ,hτ,he,ha⟩ := h
  let d' : Frame.Vector := ⟨d.o,d.x/K,d.y/K,d.b⟩
  have hu : stretch K d' = d := by
    simp only [stretch,d',mul_div_cancel₀ _ hk.ne']
  refine ⟨hv,d',r/K,div_pos hr hk,ho,hT,hξ.div_const K,hη.div_const K,hθ,hτ.div_const K,?_,?_⟩
  · intro i
    rw [coframe_scale g hk,hu,he]
    ring
  intro i
  rw [unchanged g hk,lapse g hk,div_mul_eq_mul_div,div_div_div_cancel_right₀ hk.ne']
  exact ha i

end
end Tidal.Symmetry
