import Tidal.Dial.Still

open Set Filter Topology Real
namespace Tidal.Dial
noncomputable section
open scoped Matrix Classical
open Tides Spectral Optics Residue Tidal.Frame Particle

open Turn Shadow Liouville Pulse Data
open scoped Matrix.Norms.Frobenius

variable {ι : Type} {s : Scale ι} {b : Train} {o : Orbit} {N : ι → Mat}
  {θ : ℝ → ℝ} {v : ℝ → Velocity} {C δ : ℝ} {t u : ι → ℝ}
  {j : ι → ℕ} {X : Core s.K} {n h z : s.K}

def loss (o : Orbit) (θ : ℝ → ℝ) (v : ℝ → Velocity) (t : ℝ) (N : Mat) :=
  (o.R t)^2 * Optics.weight (Instant.matrix o θ v t - N)

def unit (o : Orbit) (θ : ℝ → ℝ) (t : ℝ) :=
  Spectral.factor (pose o t (θ t)) (lapse o t (θ t))

theorem bare (hw : Tail o C) (hd : ∀ᶠ i in s.u, o.a ≤ t i)
    (hs : Rest.Slow s (fun i => v (t i))) (hn : Read s (fun i => o.n (t i)) n)
    (he : Read s (fun i => loss o θ v (t i) (N i)) 0)
    {Y} (hm : MRead s (fun i => A (pose o (t i) (θ (t i)))) Y) :
    MRead s (fun i => (unit o θ (t i))⁻¹ • N i) Y := by
  let E i := (unit o θ (t i))⁻¹ • (Instant.matrix o θ v (t i) - N i)
  have hz : MRead s E 0 := by
    apply Precision.vanish
    have hh := (((Read.two s).mul hn).pow 2).mul he
    rw [mul_zero] at hh
    apply squeezed hh
    filter_upwards [hd] with i hi
    have hv := pose_valid hi (θ (t i))
    have hl := Duration.lapse_le hw hi (θ (t i))
    have hp := lapse_pos hi (θ (t i))
    have h0 : 0 ≤ Optics.weight (Instant.matrix o θ v (t i) - N i) := sqrt_nonneg _
    rw [abs_of_nonneg (show 0 ≤ Optics.weight _ from sqrt_nonneg _)]
    unfold E loss
    rw [Precision.frobenius,Precision.frobenius,norm_smul,norm_inv,unit,
      Spectral.factor_norm hv,one_div,inv_inv,← mul_assoc,← mul_pow,mul_assoc]
    gcongr
  have hh := ((hs.matrix.mul hm).mul hs.matrix.transpose).sub hz
  rw [one_mul,Matrix.transpose_one,mul_one,sub_zero] at hh
  refine hh.congr ?_
  filter_upwards [hd] with i hi
  have hv := pose_valid hi (θ (t i))
  have hc : unit o θ (t i) ≠ 0 := factor_ne hv (lapse_pos hi _)
  have hmat : Instant.matrix o θ v (t i) =
      unit o θ (t i) • turn (v (t i)) (A (pose o (t i) (θ (t i)))) := by
    rw [Instant.matrix,Boost.rest,physical_eq hv,Matrix.mul_smul,Matrix.smul_mul]
    rfl
  unfold E
  rw [hmat,smul_sub,inv_smul_smul₀ hc]
  exact sub_sub_cancel ..

theorem quiet (hw : Tail b.o C) (w : Rest.Quiet b.o θ v)
    (r : Instant.Visit s b j t C)
    (g : View s (fun _ => b) j X t (θ ∘ t) h z)
    (m : Sample s (fun i => pose b.o (t i) (θ (t i))) n X.H 0 X.P h z)
    (l : Instant.Local s b.o t X.H) (hz : z ≠ 0)
    (hl : ns (side X.H X.P h z X.β) ≤ ns (leading X.H X.P h z X.α X.β))
    (hr : ns (leading X.H X.P h z X.α X.β) ≤ ns (side X.H X.P h z X.α))
    (hy : 0 < X.y h) (hy' : X.y h < X.k) (hd : Rest.Depth s θ t δ)
    (hu : ∀ᶠ i in s.u, crest b (j i) ≤ u i)
    (hn : Read s (fun i => loss b.o θ v (t i) (N i)) 0) :
    Read s (fun i => q (N i)) X.q ∧
    Read s (fun i => time (N i)/Duration.left b.o θ v (t i)-1) 0 ∧
    Read s (fun i => time (N i)/(proper b.o θ v (u i)-proper b.o θ v (t i))-1) 0 ∧
    ∀ᶠ i in s.u, ¬fast (N i) := by
  let p (y : ℝ) : Sky.Plane := ![θ y,0]
  have hv := w.slow l hd l.initial
  have ht := r.starts.mono fun _ h => h.active
  let M i := (unit b.o θ (t i))⁻¹ • N i
  have he : ∀ᶠ i in s.u, N i = unit b.o θ (t i) • M i := by
    filter_upwards [ht] with i hi
    exact (smul_inv_smul₀ (factor_ne (pose_valid hi _) (lapse_pos hi _)) _).symm
  obtain ⟨hf,hq,hy₀,ht₀⟩ := still g.sweep m (r.light p) l.sound hz (N := N) (M := M)
    (fun ha => bare hw ht hv m.rn hn ha) he hl hr
  have hk := (Instant.recalculate hq g.sweep.toShape true).1
  have hy₁ : Read s (fun i => position (N i)) (X.y h) := by
    simpa [Core.y,point] using hy₀
  obtain ⟨ε,ha⟩ := Rest.fit_at (p := p) g m hy hy' hk (hy₁.div hk g.sweep.radius.ne')
  obtain ⟨F,hp,h₁,h₂,h₃⟩ := ha.total_time w l hd (r.delay hu)
  have hh := ht₀.mul h₁
  rw [one_mul] at hh
  have hc : Read s (fun i => time (N i) * (b.o.h (t i)/lapse b.o (t i) (θ (t i)))) F := by
    apply hh.congr
    filter_upwards [hf] with i hi
    rw [time,if_neg hi]
    exact mul_right_comm ..
  exact ⟨hq,Instant.ratio hp hc h₂,Instant.ratio hp hc h₃,hf⟩

end
end Tidal.Dial
