import Tidal.Replica.Normal

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}

def crest (s : Model) (T x : ℝ) := IsLocalMax (length s x) T ∧
  HasDerivAt (length s x) 0 T ∧ ∃ d < 0, HasDerivAt (deriv (length s x)) d T

theorem Reference.pullback {f g : ℝ → ℝ} {c d : ℝ}
    (ht : r.o.a < t)
    (hf : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ f u)
    (he : ∀ᶠ T in 𝓝 (r.clock t), g T = c*f (r.time T))
    (hp : HasDerivAt f 0 t) (hd : HasDerivAt (deriv f) d t) :
    HasDerivAt g 0 (r.clock t) ∧
    HasDerivAt (deriv g) (c*d/(r.o.n t)^2) (r.clock t) := by
  have hh := time_own ht
  have hj := left ht.le
  have hk : Tendsto r.time (𝓝 (r.clock t)) (𝓝 t) := by
    simpa only [hj] using (r.continuous_time.tendsto (r.clock t))
  have hu := hp
  have hv := hd
  rw [← hj] at hu hv
  refine ⟨?_,?_⟩
  · have h₁ := (hu.comp _ hh).const_mul c
    rw [zero_mul,mul_zero] at h₁
    exact h₁.congr_of_eventuallyEq he
  have hg : deriv g =ᶠ[𝓝 (r.clock t)] fun T =>
      c*(deriv f (r.time T)*(r.o.n (r.time T))⁻¹) := by
    filter_upwards [he.eventually_nhds,hk.eventually hf,
      eventually_gt_nhds (r.order self_mem_Ici ht.le ht)] with T hT hd he
    exact (((hd.hasDerivAt.comp T (time_diff he)).const_mul c).congr_of_eventuallyEq hT).deriv
  have hn := r.o.npos ht.le
  have hr := (r.o.flow t ht.le).hn
  have h₁ := hr.inv hn.ne'
  rw [← hj] at h₁
  have h₂ := (((hv.mul h₁).comp (r.clock t) hh).const_mul c)
  rw [hj,hp.deriv] at h₂
  apply HasDerivAt.congr_of_eventuallyEq _ hg
  convert! h₂ using 1
  simp only [zero_mul,add_zero,Pi.inv_apply]
  ring

end
end Tidal.Replica
