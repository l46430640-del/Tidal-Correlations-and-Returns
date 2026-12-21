import Tidal.Prism.Bounds
import Tidal.Prism.Invariants
import Tidal.Prism.Special

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prism
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}
open Panorama Tides Expansion
variable {o : Turn.Orbit} {q : Polar} {g : Rotation}

open Optics
open scoped Matrix

theorem magnetic_bound {A B : Three} {M : Mat} (σ : Side)
    (hm : Twin A B M (major x) (1/x) (σ.sign*radius x) ↑(σ.sign:ℝ) ε) :
    Optics.magnetic M ≤ 9*ε^2 := by
  obtain ⟨c,s,_,hb⟩ := hm.basis
  have hi (i j) := (Complex.abs_im_le_norm _).trans (hb i j).1
  simp only [Complex.sub_im,real_back,sub_zero] at hi
  calc
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ε^2 := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        sq_le_sq.mpr ((hi i j).trans (le_abs_self _))
    _ = _ := by simp; ring

theorem low {M : Mat} (hd : 0 < δ) (hm : Mᵀ = M)
    (hM : 2*δ ≤ (Matrix.trace (M^2)).re)
    (hb : Optics.magnetic M ≤ 9*ε^2) :
    0 ≤ Optics.balance M ∧ Optics.balance M ≤ 9*ε^2/(2*δ) := by
  have h := Gauge.difference M
  have hp : 0 ≤ Optics.magnetic M := by unfold Optics.magnetic; positivity
  rw [hm,← sq] at h
  have he : 2*δ ≤ electric M := by linarith only [h,hM,hp]
  have hq := mul_pos two_pos hd
  exact ⟨div_nonneg hp (hq.le.trans he),div_le_div₀ (by positivity) hb hq he⟩

theorem strength (ht : o.a ≤ t) (hd : 0 < δ)
    (hM : 2*δ ≤ (tsq (point o t θ)).re)
    (hb : Optics.magnetic (Weyl o t θ) ≤ 9*ε^2) :
    0 ≤ Optics.balance (observation o t θ) ∧
    Optics.balance (observation o t θ) ≤ 9*ε^2/(2*δ) := by
  have hs : (Weyl o t θ)ᵀ = Weyl o t θ := by
    rw [Weyl,Matrix.transpose_smul,observation,symmetric (pose_valid ht _)]
  rw [← Optics.balance_scale _ (factor_pos ht θ).ne']
  rw [tsq,read_wave ht] at hM
  exact low hd hs hM hb

end
end Tidal.Prism
