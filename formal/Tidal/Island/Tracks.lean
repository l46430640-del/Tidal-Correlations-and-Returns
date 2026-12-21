import Tidal.Island.Directional

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Island
noncomputable section
open scoped NNReal

open Real LocalWave Weaver Quadrature
open scoped ContDiff ENat
variable {A B x y z t v C ρ P : ℝ} {W : Wave} {J K : Set ℝ}
  {g : World} {a : ℝ → ℝ} {u b : Values} {p : Point}
variable {F : ℝ → Values} {Q : ℝ → ℝ}

theorem follows {i : Reduced.Index} (h : Varies t (rates t (F t) i) F b)
    (hb : b .f = F t .s) (hq : HasDerivAt Q (current t (F t)+rates t (F t) i*F t .p) t) :
    HasDerivAt (fun r => state r (F r) (Q r) i)
      (Reduced.system.F (t,state t (F t) (Q t)) i) t := by
  rw [pde]
  rcases i with i|i
  · fin_cases i
    · apply ((hasDerivAt_id' t).neg.sub (h .l)).congr_deriv
      simp [evolution,rates,Reduced.join,AreaWave.pack]
      ring
    · apply (((h .d).const_mul 2).sub_const (log 2)).congr_deriv
      simp [evolution,rates,Reduced.join,AreaWave.pack]
      ring
    · apply (h.w.add h.grad).congr_deriv
      simp [rates,Reduced.join,AreaWave.pack]
      ring
    · apply (h.w.sub h.grad).congr_deriv
      simp [rates,Reduced.join,AreaWave.pack]
      ring
    · apply ((h.amp hb).add (h.shear_rate hb)).congr_deriv
      simp [rates,Reduced.join,AreaWave.pack]
      ring
    · apply ((h.amp hb).sub (h.shear_rate hb)).congr_deriv
      simp [rates,Reduced.join,AreaWave.pack]
      ring
  cases i
  · exact (h .f).congr_deriv (by simp [evolution,rates,Reduced.join])
  exact hq.congr_deriv (by simp [rates,Reduced.join])

theorem along_curve {H : Point → ℝ} {r l : ℝ} (hH : DifferentiableAt ℝ H (t,x))
    (ht : HasDerivAt (fun s => H (s,x)) r t)
    (hx : HasDerivAt (fun y => H (t,y)) l x)
    (ha : a t = x) (hd : HasDerivAt a v t) :
    HasDerivAt (fun s => H (s,a s)) (r+v*l) t := by
  have h := Weaver.motion hH (hasDerivAt_id' t) hd (by rw [ha])
  rwa [one_mul,(Weaver.radial hH).unique ht,(Weaver.angular hH).unique hx] at h

theorem tracks (h : Mosaic.Model A ρ C J W) (ht : A < t) (hx : |x-z| ≤ ρ) :
    Horizon.tracks Reduced.system id (fun _ => 1) (sheet W z) (t,x) := by
  intro i a ha hd
  change a t = x at ha
  simp only [Horizon.point,id_eq,sheet,one_mul,transport] at hd ⊢
  have hb := h.exact _ hx _ ht.le
  obtain ⟨R,hr,h₀,_⟩ := h.regular
  have hh := prod_mem_nhds (Ici_mem_nhds ht) (Ioo_mem_nhds (abs_lt.mp (hx.trans_lt hr)).1
    (abs_lt.mp (hx.trans_lt hr)).2)
  have hu := hd.sub_const z
  have he (j) := along_curve (H := fun p => W.y p.1 p.2 j)
    (((h₀.1 j).contDiffAt hh).differentiableAt (by simp))
    ((hb.time j).hasDerivAt (Ici_mem_nhds ht)) (hb.space j).hasDerivAt (congrArg (·-z) ha) hu
  have hq := along_curve (H := Function.uncurry W.q)
    ((h₀.2.contDiffAt hh).differentiableAt (by simp))
    (hb.time_q.hasDerivAt (Ici_mem_nhds ht)) hb.space_q (congrArg (·-z) ha) hu
  rw [← ha] at he hq hb ⊢
  exact follows (F := fun r => W.y r (a r-z)) (Q := fun r => W.q r (a r-z))
    (b := W.grad t (a t-z)) he hb.slope hq

end
end Tidal.Island
