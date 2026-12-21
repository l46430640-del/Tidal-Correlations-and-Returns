import Tidal.Projection.Trace
import Tidal.Projection.Triangle

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Projection
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open Critical (third mixed Ray)
open scoped Classical Matrix
variable {M N U V : Mat} {t c : ℂ} {x y z : ℝ}

open Turn Shadow Tidal.Frame Particle Pulse Residue Instant
open Liouville Particle.Sky Tidal.Data
variable {ι : Type} {s : Scale ι} {m n : ι → Mat} {X Y Z' : Z s.K}
  {v : ι → Velocity} {σ : s.K}

theorem quiet_data (h : MRead s m (diag X Y Z')) (hx : Guard.Fits X Y Z') :
    ∃ (b a : s.K) (u : Z s.K), 0 < b ∧ Read s (fun i => base (m i)) b ∧
      Read s (fun i => base (m i)/slack (m i)) a ∧ CRead s (fun i => slope (m i)) u ∧
      ∀ᶠ i in s.u, ‖invariant (m i)‖ < power (m i) := by
  have hp := power_read h
  have hq := quadratic_read h
  obtain ⟨hp',he⟩ := strict hx
  have hq' := hq.normSq
  simp only [Complex.normSq_eq_norm_sq] at hq'
  have hd := (hp.pow 2).sub hq'
  have hf := hd.positive (sub_pos.mpr he)
  obtain ⟨d,hs,hd',hd₂⟩ := hd.sqrt (hf.mono fun _ hi => hi.le)
  have hd₀ : 0 < d := lt_of_le_of_ne hd' (by
    rintro rfl
    rw [zero_pow (by decide : 2 ≠ 0)] at hd₂
    exact (sub_pos.mpr he).ne hd₂)
  have hb := (hp.add hs).div (Read.two s) two_ne_zero
  refine ⟨_,_,_,div_pos (add_pos hp' hd₀) zero_lt_two,hb,hb.div hs hd₀.ne',
    hq.div (hp.add hs).cast ((map_ne_zero _).mpr (add_pos hp' hd₀).ne'),?_⟩
  filter_upwards [hf] with i hi
  nlinarith only [hi,pos (m i),norm_nonneg (invariant (m i))]

theorem quiet_image (h : MRead s m (diag X Y Z')) (hx : Guard.Fits X Y Z')
    {a : s.K} {u : Z s.K} (ha : Read s (fun i => base (m i)/slack (m i)) a)
    (hu : CRead s (fun i => slope (m i)) u) :
    ∃ A B D, A = -(B+D) ∧ MRead s (fun i => foot (m i)) (diag A B D) := by
  let f (z : Z s.K) := cx a*(z-u*star z)
  have hv : cx a • (diag X Y Z' - u • (diag X Y Z')ᴴ) = diag (f X) (f Y) (f Z') := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [diag,f]
  refine ⟨f X,f Y,f Z',?_,?_⟩
  · rw [hx.zero]
    simp only [f,star_neg,star_add]
    ring
  rw [← hv]
  exact (h.sub ((adjoint_read h).smul hu)).smul ha.cast

/-- The projected diagonal has three equal moduli, including at zero model
quadratic trace. No lower bound on the quadratic trace is required. -/
theorem quiet (h : MRead s m (diag X Y Z')) (hx : Guard.Fits X Y Z') :
    Read s (fun i => defect (m i) False) 0 := by
  obtain ⟨b,a,u,hb,h₁,h₂,h₃,h₄⟩ := quiet_data h hx
  obtain ⟨A,B,D,he,hf⟩ := quiet_image h hx h₂ h₃
  have hn := (quadratic_read hf).eq (CRead.zero s) (h₄.mono fun _ hi => (projected hi).1)
  have hp := (power_read hf).eq h₁ (h₄.mono fun _ hi => (projected hi).2)
  have hu := (cubic_read hf).normSq
  simp only [Complex.normSq_eq_norm_sq,balanced he hn,hp] at hu
  apply matched (by positivity) hu
  simpa [model] using (h₁.pow 3).div (Read.ofNat s 3) (by norm_num)

end
end Tidal.Projection
