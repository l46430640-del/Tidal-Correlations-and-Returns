import Tidal.Spectrum.Triple

open Set Filter Topology Real
namespace Tidal.Spectral
noncomputable section
open Turn Tidal.Frame Residue Tides
open scoped Classical

variable {I J u v w z : ℂ}

theorem maximal (I J : ℂ) :
    ∃ u, Root I J u ∧ ∀ z, Root I J z → ‖z‖ ≤ ‖u‖ := by
  obtain ⟨a,b,c,h⟩ := split I J
  rcases le_total ‖a‖ ‖b‖ with ha|ha
  · rcases le_total ‖b‖ ‖c‖ with hb|hb
    · refine ⟨c,h.right,fun z hz => ?_⟩
      rcases h.roots.mp hz with rfl|rfl|rfl <;> order
    refine ⟨b,h.mid,fun z hz => ?_⟩
    rcases h.roots.mp hz with rfl|rfl|rfl <;> order
  rcases le_total ‖a‖ ‖c‖ with hb|hb
  · refine ⟨c,h.right,fun z hz => ?_⟩
    rcases h.roots.mp hz with rfl|rfl|rfl <;> order
  refine ⟨a,h.left,fun z hz => ?_⟩
  rcases h.roots.mp hz with rfl|rfl|rfl <;> order

def biggest (I J : ℂ) := Classical.choose (maximal I J)
def radius (I J : ℂ) := ‖biggest I J‖

theorem biggest_root (I J : ℂ) : Root I J (biggest I J) :=
  (Classical.choose_spec (maximal I J)).1

theorem Root.le (h : Root I J z) : ‖z‖ ≤ radius I J :=
  (Classical.choose_spec (maximal I J)).2 z h

theorem nonneg (I J : ℂ) : 0 ≤ radius I J := norm_nonneg _
theorem bound (I J : ℂ) : radius I J ≤ 1+‖I‖+‖J‖ :=
  (biggest_root I J).bound

theorem sum_bound (I J : ℂ) : ‖I‖ ≤ 3*radius I J^2 := by
  obtain ⟨a,b,c,h⟩ := split I J
  have hh (u v : ℂ) (hu : Root I J u) (hv : Root I J v) :
      ‖u*v‖ ≤ radius I J^2 := by
    rw [norm_mul,sq]
    exact mul_le_mul hu.le hv.le (norm_nonneg _) (nonneg I J)
  calc
    ‖I‖ = ‖a*b+b*c+c*a‖ := by rw [← h.pair,norm_neg]
    _ ≤ _ := by
      linarith only [norm_add_le (a*b+b*c) (c*a),norm_add_le (a*b) (b*c),
        hh _ _ h.left h.mid,hh _ _ h.mid h.right,hh _ _ h.right h.left]

theorem residual (I J z : ℂ) : (‖z‖-radius I J)^3 ≤ ‖z^3-I*z-J‖ := by
  obtain ⟨a,b,c,h⟩ := split I J
  have hh (x) (hx : Root I J x) : ‖z‖-radius I J ≤ ‖z-x‖ :=
    (sub_le_sub_left hx.le _).trans (norm_sub_norm_le ..)
  by_cases hz : ‖z‖ ≤ radius I J
  · exact (Odd.pow_nonpos (by decide : Odd 3) (sub_nonpos.mpr hz)).trans (norm_nonneg _)
  have hp := sub_nonneg.mpr (not_le.mp hz).le
  rw [h.factor,norm_mul,norm_mul,pow_succ,sq]
  gcongr
  · exact hh a h.left
  · exact hh b h.mid
  exact hh c h.right

theorem perturb (I J K L : ℂ) :
    |radius I J-radius K L|^3 ≤
      ‖I-K‖*(1+‖I‖+‖J‖+‖K‖+‖L‖)+‖J-L‖ := by
  have aux (I J K L : ℂ) :
      (radius I J-radius K L)^3 ≤ ‖I-K‖*(1+‖I‖+‖J‖)+‖J-L‖ := by
    let z := biggest I J
    have hz : z^3-I*z-J = 0 := biggest_root I J
    apply (residual K L z).trans
    rw [show z^3-K*z-L = (I-K)*z+(J-L) by linear_combination hz]
    apply (norm_add_le ..).trans
    rw [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (bound I J) (norm_nonneg _)) le_rfl
  rcases le_total (radius K L) (radius I J) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    apply (aux I J K L).trans
    gcongr 2
    linarith only [norm_nonneg K,norm_nonneg L]
  rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub,norm_sub_rev I,norm_sub_rev J]
  apply (aux K L I J).trans
  gcongr
  linarith only [norm_nonneg I,norm_nonneg J]

theorem continuous_radius : Continuous (fun p : ℂ × ℂ => radius p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  let f := fun q : ℂ × ℂ =>
    ‖q.1-p.1‖*(1+‖q.1‖+‖q.2‖+‖p.1‖+‖p.2‖)+‖q.2-p.2‖
  have hf : Continuous f := by unfold f; fun_prop
  have ht : Tendsto f (𝓝 p) (𝓝 0) := by simpa [ContinuousAt,f] using hf.continuousAt (x := p)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds (pow_pos hε 3))] with q hq
  rw [Real.dist_eq]
  exact lt_of_pow_lt_pow_left₀ 3 hε.le ((perturb q.1 q.2 p.1 p.2).trans_lt hq)

end
end Tidal.Spectral
