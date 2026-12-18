import Tidal.Echo.Twins
import BianchiIX.Statistics.GaussDigits

open Set Filter Topology Real
namespace Tidal.Resolution
noncomputable section
open BianchiIX Entropy MeasureTheory
open scoped Classical ENNReal

open Echo (Legal graft)
open Metric (closedBall mem_closedBall)

variable {x y u v : ℝ} {n d e : ℕ}

theorem stretch (x : ℝ) (n : ℕ) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    |gaussWord (word x n).val v-gaussWord (word x n).val u| ≤ 2*len x n*|v-u| := by
  simp only [← Real.norm_eq_abs]
  apply Convex.norm_image_sub_le_of_norm_deriv_le _ _
    (convex_Icc (0:ℝ) 1) (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv)
  · exact fun _ ht => (hasDerivAt_gaussWord_prefix (digits x) n ht.1).differentiableAt
  exact fun _ ht => by rw [Real.norm_eq_abs]; exact (gaussPrefix_density_bounds (digits x) n ht).2

theorem interval (hd : 1 ≤ d) (he : e ∈ Icc d (d+1)) (hu : u ∈ Ioo (0:ℝ) 1) :
    gaussWord [e] u ∈ Icc (1/((d:ℝ)+2)) (1/d) := by
  have hp : 0 < (d:ℝ) := by positivity
  have hl : (d:ℝ) ≤ e := Nat.cast_le.mpr he.1
  have hh : (e:ℝ) ≤ d+1 := by exact_mod_cast he.2
  change 1/((d:ℝ)+2) ≤ 1/(e+u) ∧ 1/((e:ℝ)+u) ≤ 1/d
  exact ⟨one_div_le_one_div_of_le (by linarith [hu.1]) (by linarith [hu.2]),
    one_div_le_one_div_of_le hp (by linarith [hu.1])⟩

def radius (x : ℝ) (n d : ℕ) := 4*len x n/(d:ℝ)^2

theorem adjacent (hx : Point x) (hn : digit x n = d) (hd : 1 ≤ d)
    (he : e ∈ Icc d (d+1)) (hu : u ∈ Ioo (0:ℝ) 1) :
    graft (word x n).val [e] u ∈ closedBall x (radius x n d) := by
  have h₁ : gaussMap^[n] x ∈ Icc (1/((d:ℝ)+2)) (1/d) := by
    have hv := hx.reciprocal n
    rw [hn] at hv
    have hh := interval hd (show d ∈ Icc d (d+1) by exact ⟨le_rfl,by omega⟩) (hx.iter (n+1)).1
    change 1/((d:ℝ)+gaussMap^[n+1] x) ∈ _ at hh
    rwa [← hv,one_div_one_div] at hh
  have h₂ := interval hd he hu
  have h₃ : 1/(d:ℝ)-1/(d+2) ≤ 2/(d:ℝ)^2 := by
    have hp : 0 < (d:ℝ) := by positivity
    field_simp
    linarith
  have h₄ : |gaussWord [e] u-gaussMap^[n] x| ≤ 2/(d:ℝ)^2 := by
    rw [abs_le]
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  have hm := stretch x n (hx.iter n).1 (gaussWord_mem_open_unit [e] (by simpa using hd.trans he.1) hu)
  rw [hx.prefix] at hm
  rw [mem_closedBall,Real.dist_eq]
  refine (hm.trans (mul_le_mul_of_nonneg_left h₄ (by have := len_pos x n; positivity))).trans_eq ?_
  unfold radius
  ring

theorem width_one (hd : 1 ≤ d) (he : e ∈ Icc d (d+1)) :
    ENNReal.ofReal (1/(6*(d:ℝ)^2)) ≤ volume (gaussCylinder [e]) := by
  have hh : 0 < e := hd.trans he.1
  have hl : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hu : (e:ℝ) ≤ d+1 := by exact_mod_cast he.2
  rw [show gaussCylinder [e] = Ioo (1/((e:ℝ)+1)) (1/e) from
    gaussCylinder_singleton ⟨e,hh⟩,Real.volume_Ioo]
  apply ENNReal.ofReal_le_ofReal
  have hk : (e:ℝ)*(e+1) ≤ 6*(d:ℝ)^2 := by
    calc
      _ ≤ (2*d:ℝ)*(3*d) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  refine (one_div_le_one_div_of_le (by positivity) hk).trans_eq ?_
  field_simp
  ring

variable {A : Set ℝ}

theorem loss (hA : MeasurableSet A) (hx : Point x)
    (hn : digit x n = d) (hd : 1 ≤ d) (he : e ∈ Icc d (d+1))
    (hm : 1/2 ≤ volume (Echo.omitted A (word x n).val [e])) :
    ENNReal.ofReal (1/384)*volume (closedBall x (radius x n d)) ≤
      volume (Aᶜ ∩ closedBall x (radius x n d)) := by
  let w := (word x n).val
  let M := Echo.omitted A w [e]
  have hw := (word x n).property.2
  have hl : Legal [e] := by simpa [Legal] using hd.trans he.1
  have hM : MeasurableSet M :=
    measurableSet_Ioo.inter ((Echo.graft_meas w [e]).measurable hA.compl)
  have hs : gaussWord [e] '' M ⊆ Ioo (0:ℝ) 1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact gaussWord_mem_open_unit _ hl hz.1
  have h₀ := gaussWord_image_measure_ge w hw ((measurableEmbedding_gaussWord _).measurableSet_image'
    hM) hs
  have h₁ := gaussWord_image_measure_ge [e] hl hM inter_subset_left
  have h₂ := mul_le_mul' (mul_le_mul_right (width_one hd he) (1/2)) hm
  have h₃ : volume (gaussCylinder w) = ENNReal.ofReal (len x n) := length x n
  refine le_trans ?_ ((le_trans (mul_le_mul_right (h₂.trans h₁) _) h₀).trans (measure_mono ?_))
  · rw [h₃,Real.volume_closedBall]
    have hp := len_pos x n
    have hh : (1/2:ℝ≥0∞) = ENNReal.ofReal (1/2) := by simp
    rw [hh,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    unfold radius
    exact le_of_eq (congrArg _ (by ring))
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  exact ⟨hz.2,adjacent hx hn hd he hz.1⟩

end
end Tidal.Resolution
