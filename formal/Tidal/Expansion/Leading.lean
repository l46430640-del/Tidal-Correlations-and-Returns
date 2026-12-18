import Tidal.Expansion.Match
import Tidal.Expansion.Moments
import Tidal.Near.Box

open Real
namespace Tidal.Expansion
noncomputable section
open Turn Tidal.Frame Vacuum
open Shadow Pulse Filter

def spectrumFits (M : Three) (y a b ε : ℝ) : Prop :=
  ∃ h : M.IsHermitian, ∃ σ : Equiv.Perm (Fin 3),
    ∀ i, |h.eigenvalues (σ i) - ![y,a-y,b-y] i| ≤ ε

private theorem flip {M : Three} {y a b ε : ℝ} (e : spectrumFits M y a b ε) :
    spectrumFits M y b a ε := by
  obtain ⟨h,σ,H⟩ := e
  refine ⟨h,(Equiv.swap 1 2).trans σ,fun i => ?_⟩
  fin_cases i
  · simpa [Equiv.swap_apply_def] using H 0
  · simpa using H 2
  · simpa using H 1

private theorem diagonalEstimate (r : Polar) (m : Taub.Profile) (hr : r.H = 1) (hh : r.h = m.h) :
    spectrumFits (expansion r) (m.P*m.h/2) m.N (1-m.N)
      (2*‖Zoom.coords r - Zoom.coords (Zoom.seed m)‖) := by
  let ε := ‖Zoom.coords r - Zoom.coords (Zoom.seed m)‖
  have hε : 0 ≤ ε := norm_nonneg _
  have H (i : Fin 8) :
      |Zoom.coords r i - Zoom.coords (Zoom.seed m) i| ≤ ε := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm (Zoom.coords r - Zoom.coords (Zoom.seed m)) i
  have hN : |r.n-m.N| ≤ ε := H 0
  have hD : |r.D| ≤ ε := by simpa [Zoom.coords,Zoom.seed] using H 2
  have hP : |r.P-m.P| ≤ ε := H 3
  have hJ : |r.J| ≤ ε := by simpa [Zoom.coords,Zoom.seed] using H 4
  have hc : |m.h| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp
    (by linarith only [m.unit,sq_nonneg m.z])
  have hp : |(r.P-m.P)*m.h| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans hP
  have hj : |r.J*m.h| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans hJ
  have h : (expansion r).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨h,?_⟩
  obtain ⟨σ,hσ⟩ := matchEigenvalues h ![m.P*m.h/2,m.N-m.P*m.h/2,1-m.N-m.P*m.h/2]
  have hs : ∑ i, ∑ j, (expansion r i j -
      Matrix.diagonal ![m.P*m.h/2,m.N-m.P*m.h/2,1-m.N-m.P*m.h/2] i j)^2 ≤ (2*ε)^2 := by
    simp [Fin.sum_univ_three,expansion,Matrix.diagonal,space,gamma,tr,Polar.rates,hr,hh]
    linear_combination 2*(sq_le_sq.mpr (hN.trans (le_abs_self _))) +
      3/4*(sq_le_sq.mpr (hp.trans (le_abs_self _))) +
      1/2*(sq_le_sq.mpr (hj.trans (le_abs_self _))) +
      1/2*(sq_le_sq.mpr (hD.trans (le_abs_self _))) + 1/4*(sq_nonneg ε)
  refine ⟨σ,fun i => ?_⟩
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ 2*ε)
  rw [sq_abs]
  exact (Finset.single_le_sum (f := fun k => (h.eigenvalues (σ k) -
    ![m.P*m.h/2,m.N-m.P*m.h/2,1-m.N-m.P*m.h/2] k)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (hσ.trans hs)

private theorem normalized {g : Weaver.Metric} {o : Orbit} {t x c : ℝ}
    (s : Weaver.Cylinder g) (ht : o.a ≤ t) (h : Match g o c t x) :
    (o.h t)⁻¹ • actualExpansion g o t x =
      expansion ((⟨o,c,t,x⟩ : Zoom.Chart).field 0 0) := by
  rw [measured s ht h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [expansion,space,gamma,tr,Polar.rates,Zoom.Chart.field,Zoom.Chart.H,pose] <;> ring

/-- In the late windows the normalized spectrum of the *actual* expansion,
including multiplicities, tends to (y, alpha-y, beta-y) with no gap hypothesis. -/
theorem leading {ι : Type} {l : Filter ι} {a : ι → Train} {j : ι → ℕ} {C : ℝ}
    {g : ι → Weaver.Metric} {t x c : ι → ℝ}
    (ht : Tendsto (current a j) l atTop)
    (hw : ∀ᶠ i in l, Window (a i) (j i) (t i) C)
    (hs : ∀ᶠ i in l, Weaver.Cylinder (g i) ∧ Match (g i) (a i).o (c i) (t i) (x i)) :
    ∃ b > (0:ℝ), ∀ᶠ i in l,
      let o := (a i).o
      let u := origin (a i) (j i)
      spectrumFits ((o.h (t i))⁻¹ • actualExpansion (g i) o (t i) (x i))
        (u.y (tilt (o.s (t i)) (x i))) u.α u.β (2*exp (-(b*Flux.Xi (current a j i)))) := by
  obtain ⟨b,hb,he⟩ := Zoom.window_accuracy ht hw x c
  refine ⟨b,hb,?_⟩
  filter_upwards [hw,hs,he] with i w s e
  let m := Zoom.approx (a i) (j i) (t i) (x i)
  let u := origin (a i) (j i)
  let d := Zoom.chartAt (a i) (c i) (t i) (x i)
  let o := (a i).o
  have h := Pulse.active w.arc
  have hh : (d.field 0 0).H = 1 := by
    simp [Zoom.Chart.field,Zoom.chartAt,Zoom.Chart.H,pose,d]
    exact (o.hpos h).ne'
  have hθ : (d.field 0 0).h = m.h := by simp [d,m,Zoom.Chart.field,Zoom.approx,Zoom.chartAt,pose]
  have H := diagonalEstimate (d.field 0 0) m hh hθ
  have hy : m.P*m.h/2 = u.y (tilt (o.s (t i)) (x i)) := by
    simp only [m,u,Zoom.approx,origin,Core.y,o]
    ring
  rw [hy] at H
  have H' : spectrumFits (expansion (d.field 0 0)) (u.y (tilt (o.s (t i)) (x i)))
      u.α u.β (2*Zoom.error d m) := by
    have hN : m.N = u.α ∨ m.N = u.β := (Zoom.choices u (o.n (t i)/o.h (t i))).1
    have hsum : u.α+u.β = 1 := (Zoom.sweep (a i) (j i)).sum
    rcases hN with ha|ha
    · rw [ha, show 1-u.α = u.β by linarith only [hsum]] at H
      exact H
    rw [ha, show 1-u.β = u.α by linarith only [hsum]] at H
    exact flip H
  obtain ⟨hM,σ,Hσ⟩ := H'
  dsimp only
  rw [normalized s.1 h s.2]
  exact ⟨hM,σ,fun k => (Hσ k).trans (by gcongr)⟩

end
end Tidal.Expansion
