import Tidal.Stability.Both

open Set Filter Topology Real
namespace Tidal.Stability
noncomputable section
open Domain
open scoped Classical ContDiff

/-! One smooth curve of initial data. On finite time slabs the
comparison is uniform over the entire spatial cover. -/

variable {ι : Type} [Fintype ι] {A P : ℝ} {E : System ι} {f : ℝ → Point → Vec ι}

def slice (f : ℝ → Point → Vec ι) (A : ℝ) (p : Point) := f p.1 (A,p.2)

structure Family (E : System ι) (A P : ℝ) (f : ℝ → Point → Vec ι) : Prop where
  pos : 0 < P
  solve : ∀ r, Sol E P (f r)
  start : ContDiff ℝ ∞ (slice f A)

def Stable (A : ℝ) (f : ℝ → Point → Vec ι) :=
  ∀ r B : ℝ, ∃ C > (0:ℝ), ∀ᶠ s in 𝓝 r,
    ∀ t, |t-A| ≤ B → ∀ x, ‖f s (t,x)-f r (t,x)‖ ≤ C*|s-r|

variable (h : Family E A P f)
include h

theorem Family.bound : Stable A f := by
  intro r B
  obtain ⟨k,hk,hb⟩ := slab_estimate h.pos (h.solve r) A B
  obtain ⟨L,hL⟩ := (h.start.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_closedBall r 1).prod (isCompact_Icc (a := (0:ℝ)) (b := P)))
  let C := k*((L:ℝ)+1)
  have hc : 0 < C := mul_pos hk (by positivity)
  refine ⟨C,hc,?_⟩
  have hs : Continuous (fun s : ℝ => C*|s-r|) := by fun_prop
  filter_upwards [Metric.closedBall_mem_nhds r one_pos,
    hs.continuousAt.eventually (gt_mem_nhds (show C*|r-r| < 1 by simp))] with s hu hv t ht x
  have ha (y : ℝ) (hy : y ∈ Icc 0 P) : ‖f s (A,y)-f r (A,y)‖ ≤ ((L:ℝ)+1)*|s-r| := by
    have hw := hL.norm_sub_le (mk_mem_prod hu hy)
      (mk_mem_prod (Metric.mem_closedBall_self zero_le_one) hy)
    simp only [slice,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_eq_left
      (abs_nonneg (s-r)),Real.norm_eq_abs] at hw
    exact hw.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have hh := hb _ (h.solve s) _ (by positivity) ha t ht x
  rw [← mul_assoc] at hh
  exact (min_le_iff.mp hh).resolve_right hv.not_ge

theorem Family.joint : Continuous (fun p : ℝ × Point => f p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨r,t,x⟩
  obtain ⟨C,_,hh⟩ := h.bound r (|t-A|+1)
  have ht : Continuous (fun q : ℝ × Point => |q.2.1-A|) := by fun_prop
  have hd : Tendsto (fun q : ℝ × Point => f q.1 q.2 - f r q.2) (𝓝 (r,t,x)) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun q : ℝ × Point => C*|q.1-r|)
    · filter_upwards [(continuous_fst.tendsto (r,t,x)).eventually hh,
        (ht.tendsto (r,t,x)).eventually (gt_mem_nhds (show |t-A| < |t-A|+1 by linarith))]
        with q hq hu
      exact hq _ hu.le q.2.2
    · simpa using ((show Continuous (fun q : ℝ × Point => C*|q.1-r|) by fun_prop).tendsto (r,t,x))
  have he := hd.add (((h.solve r).smooth.continuous.comp continuous_snd).tendsto (r,t,x))
  simpa [ContinuousAt,Function.comp_def] using he

end
end Tidal.Stability
