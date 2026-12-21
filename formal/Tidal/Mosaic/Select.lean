import Tidal.Mosaic.Accuracy
import Tidal.Mosaic.Protect
import Tidal.Recover.Family
import Tidal.Reduced.Traveller

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Mosaic
noncomputable section
open scoped NNReal

open Real Collar Quadrature Reduced
open scoped ContDiff ENat
variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {i j : ι}
  {P r x y A B E C s t u κ c θ : ℝ} {d e : Piece} {f : ι → Piece}
  {G g : World} {w : ι → World} {o : Turn.Orbit} {k : ℕ} {R V : ℝ → ℝ}
open Horizon Landing Regularity
variable {l h q ε δ : ℝ} {K J : Set ℝ}

/-- A single arc selected with a length budget and a return slice.
The strip needs only its first derivative for controlling the observers. -/
structure Selected (o : Turn.Orbit) (κ c θ P s r l h δ t : ℝ) (J K : Set ℝ)
    (G : World) : Prop where
  later : s < t
  small : exp (-3*clock o κ t) ≤ log 2
  strip : Recover.Strip o κ c θ t 1 G
  cost : volume.real (Icc l h \ K) ≤ δ
  model : ∃ (w D b ρ C ε : ℝ) (m : ℕ) (q : ℝ) (d : Piece),
    0 < C ∧ 4 ≤ m ∧ 1 < q ∧ 2*(C*exp (-clock o κ t)) ≤ r ∧
    Tiling.Replacement o κ (exp κ) c t θ l h P w D b ρ C ε m q J d K ∧
    Through P (clock o κ t) d G

omit [Fintype ι] in
theorem select (ho : Generic.Survey o C) (hg : Radial o κ c θ P g) (hs : o.a ≤ s)
    (hr : Remaining R (rays g)) (hR : R (clock o κ s) ≤ r)
    (hh : l < h) (hp : h-l ≤ P) (hθ : ∀ x ∈ Icc l h, sin (θ+exp κ*x) ≠ 0)
    (hj : IsOpen J) (hq : 1 < q) (hJ : q ∈ J)
    (hδ : 0 < δ) (hE : 0 < E) (hk : 1 ≤ k) :
    ∃ G t K, Selected o κ c θ P s r l h δ t J K G ∧
      Tiling.confined (l-r) (h+r) P (G.record (clock o κ s)) (g.record (clock o κ s)) ∧
      Close k (clock o κ s) E (full G) (full g) := by
  obtain ⟨m,hm,_,_,hu⟩ := Recover.recovery ho hg.freq k
  obtain ⟨Y,σ,S,hc,hy,he⟩ := hu q hq
  have ha := sub_pos.mpr hh
  obtain ⟨D,hD,hd⟩ := exists_between (show 0 < min 1 (δ/(2*(h-l))) by positivity)
  rw [lt_min_iff,lt_div_iff₀ (by positivity)] at hd
  obtain ⟨L,B,_,hb⟩ := he l h θ hh hp hθ J hj hJ c D hD hd.1
  have hr' := (hr.pos _).trans_le hR
  have hf := Tiling.safe hc.data.late L hh (lt_min hD hr')
  have ht := (tendsto_exp_atBot.comp
    (hc.data.late.top.const_mul_atTop_of_neg (by norm_num : (-3:ℝ) < 0))).eventually
      (ge_mem_nhds (lt_min hE (log_pos (by norm_num : (1:ℝ) < 2))))
  rw [hc.index] at hf ht
  obtain ⟨i,⟨p,K,G,hp',hG,hg'⟩,hw,h₁,hi⟩ :=
    (hb.and (hf.and (ht.and (hy.eventually (eventually_gt_atTop s))))).exists
  rw [Function.comp_apply,le_min_iff] at h₁
  refine ⟨G,Y i,K,⟨hi,h₁.2,hg'.lower hk,?_,_,_,_,_,_,_,m,q,p,S.pos _ _,hm,hq,?_,hp',hG⟩,
    hg.support hG hr hs hi.le hp'.valid hp'.support hR,?_⟩
  · rw [hp'.measure]
    have hw' := (div_le_iff₀ (Tiling.mesh hh _).width).mpr hw |>.trans (min_le_left ..)
    exact (mul_le_mul_of_nonneg_left (add_le_add_right hw' D) ha.le).trans
      (by linarith only [hd.2])
  · apply hw.trans
    have he' : exp (-clock o κ (Y i)/2) ≤ 1 :=
      exp_le_one_iff.mpr (by linarith only [hg'.positive])
    exact (mul_le_of_le_one_right (le_min hD.le hr'.le)
      ((Tiling.upper hh _).trans he')).trans (min_le_right ..)
  · have h₀ := hg'.near s ⟨hs,hi.le⟩
    rw [← hg.slices _ hs] at h₀
    exact (near_close hg.toSolution hG.toSolution h₀).relax h₁.1

end
end Tidal.Mosaic
