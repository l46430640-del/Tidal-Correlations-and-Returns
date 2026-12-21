import Tidal.Focus.Initial

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

open Weaver Geometry Tidal.Frame Quadrature AreaWave

variable {s : Model} {A d t x b M k : ℝ} {z : Point} {hd : 0 < d} {F : Field}

/-- A regular starting collar suffices for a gap independent of the
late endpoint. The two bounds concern just the lapse and the twist. -/
structure Collar (s : Model) (A k b c : ℝ) : Prop where
  length : 0 < b
  twist : 0 < c
  early : ∀ t ∈ Icc A (A+b), ∀ x, k*b*s.N (t,x) ≤ 1 ∧ c*s.N (t,x) ≤ s.D (t,x)

theorem collar (s : Model) (A : ℝ) (hk : 0 < k) : ∃ b c : ℝ, Collar s A k b c := by
  let D := Icc A (A+1) ×ˢ Icc 0 s.P
  have hc : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hi : D.Nonempty := ⟨(A,0),left_mem_Icc.mpr (by linarith),left_mem_Icc.mpr s.period.le⟩
  obtain ⟨p,_,hp⟩ := hc.exists_isMaxOn hi s.smooth_N.continuous.continuousOn
  have ht : Continuous s.D := s.solution.sm_d.exp.continuous
  obtain ⟨q,_,hq⟩ := hc.exists_isMinOn hi
    (ht.div s.smooth_N.continuous (fun z => (s.Npos z).ne')).continuousOn
  let b := min 1 (1/(k*s.N p))
  have hu := s.Npos p
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b,s.D q/s.N q,hb,div_pos (s.Dpos _) (s.Npos _),?_⟩
  intro t h x
  obtain ⟨m,hh,_⟩ := existsUnique_sub_zsmul_mem_Ico s.period x 0
  have hm : (t,x-m • s.P) ∈ D := ⟨⟨h.1,h.2.trans (add_le_add_right (min_le_left ..) _)⟩,
    Ico_subset_Icc_self (by simpa using hh)⟩
  have hr : s.N (t,x-m • s.P) = s.N (t,x) := (repeats s t).2.1.sub_zsmul_eq ..
  have hv : s.D (t,x-m • s.P) = s.D (t,x) := (repeats s t).2.2.sub_zsmul_eq ..
  have h₁ := hr.symm.trans_le (hp hm)
  have h₂ : s.D q/s.N q ≤ s.D (t,x-m • s.P)/s.N (t,x-m • s.P) := hq hm
  rw [hr,hv] at h₂
  refine ⟨?_,(le_div_iff₀ (s.Npos _)).mp h₂⟩
  have hx : b ≤ 1/(k*s.N p) := min_le_right ..
  apply (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ k*b by positivity)).trans
  linarith only [(le_div_iff₀ (by positivity)).mp hx]

end
end Tidal.Focus
