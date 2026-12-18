import Tidal.Near.Room
import Tidal.Near.Roots
import Tidal.Instant.Layer

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Pulse Shadow Tides Residue

/-! The previous shear can be retained in the metric calculation.
For a typical crossing the small twist estimate makes it unnecessary. -/

variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ} {C : ℝ}
  {t θ : ι → ℝ} {x : Core s.K} {n h z : s.K}

theorem pi_small {α : Type} [Fintype α] {f : ι → α → ℝ}
    (h : ∀ k, Read s (fun i => f i k) 0) : Read s (fun i => ‖f i‖) 0 := by
  have hs (u : Finset α) : Read s (fun i => ∑ k ∈ u, |f i k|) 0 := by
    induction u using Finset.induction_on with
    | empty => simpa using Read.zero s
    | insert a u hu ih =>
      simpa only [Finset.sum_insert hu,abs_zero,zero_add] using! ((h a).abs.add ih)
  refine squeezed (hs Finset.univ) (.of_forall fun i => ?_)
  rw [abs_of_nonneg (norm_nonneg _)]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun k => |f i k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)

theorem read_axis (m : Anchor s a j x) (p : Sample s (atPoint a t θ) n x.H 0 x.P h z) :
    Read s (fun i => (a i).o.n (t i)/(a i).o.h (t i)-axis (a i) (j i) (t i)) 0 := by
  have hf := p.rn.div p.rH m.pos.ne'
  rcases Optics.identify p m.sweep with he|he
  · have hg := (hf.eq_of_sub m.read_α (by rw [he,mul_div_cancel_left₀ _ m.pos.ne'])).abs
    rw [abs_zero] at hg
    exact squeezed hg (.of_forall fun i => (choices (origin (a i) (j i))
      ((a i).o.n (t i)/(a i).o.h (t i))).2.1)
  have hg := (hf.eq_of_sub m.read_β (by rw [he,mul_div_cancel_left₀ _ m.pos.ne'])).abs
  rw [abs_zero] at hg
  exact squeezed hg (.of_forall fun i => (choices (origin (a i) (j i))
    ((a i).o.n (t i)/(a i).o.h (t i))).2.2)

theorem data (m : Anchor s a j x) (p : Sample s (atPoint a t θ) n x.H 0 x.P h z)
    (c : ι → ℝ) :
    Read s (fun i => error (chartAt (a i) (c i) (t i) (θ i))
      (approx (a i) (j i) (t i) (θ i))) 0 := by
  have hh := p.rH.div p.rH m.pos.ne'
  rw [div_self m.pos.ne'] at hh
  have dp := (p.rP.div p.rH m.pos.ne').eq_of_sub (m.P.div m.H m.pos.ne') rfl
  have h₁ := p.rD.div p.rH m.pos.ne'
  have h₂ := p.rJ.div p.rH m.pos.ne'
  have h₃ := p.rC.div p.rH m.pos.ne'
  rw [zero_div] at h₁ h₂ h₃
  unfold error
  apply pi_small
  intro k
  fin_cases k <;> simp [coords,seed,Chart.field,chartAt,approx,pose,Chart.H]
  · exact read_axis m p
  · exact hh.eq_of_sub (Read.one s) rfl
  · exact h₁
  · exact dp
  · exact h₂
  · exact h₃
  · exact Read.zero s
  exact Read.zero s

theorem window_data {u : Ultrafilter ι} (ht : Tendsto (current a j) u atTop)
    (hw : ∀ᶠ i in u, Window (a i) (j i) (t i) C) (θ c : ι → ℝ) :
    Read (Instant.fine ht) (fun i => error (chartAt (a i) (c i) (t i) (θ i))
      (approx (a i) (j i) (t i) (θ i))) 0 := by
  have e := Instant.fine_epoch (hw.mono fun _ h => h.toControlled) ht
  obtain ⟨x,m⟩ := e.base
  obtain ⟨h,z,n,D,_,p⟩ := central_window e m hw θ
  have r : Instant.Layer (Instant.fine ht) (fun i => (a i).o) t x.H :=
    ⟨(hw.and (ht.eventually (Instant.begin_late C))).mono fun i w =>
      w.2 (a i) (j i) (t i) rfl w.1,p.rH,m.pos⟩
  have hD := (p.rD.pow 2).eq (r.wall r.initial).2.2.2
    (r.starts.mono fun i hi => sq_sqrt ((a i).o.φpos hi.active).le)
  rw [sq_eq_zero_iff.mp hD] at p
  exact data m p c

end
end Tidal.Zoom
