import Tidal.Percentile.Series

open Set Filter Topology Real
namespace Tidal.Percentile
noncomputable section
open BianchiIX Entropy Deviation Crossover MeasureTheory Letter
open scoped Classical ENNReal

def Close (r : ℝ) (L : ℕ) (x : ℝ) (X : ℕ → ℝ) :=
  ∀ i ≥ L, |X i-Ranks.rank (gaussMap^[i] x)| ≤ r

variable {ε r x y : ℝ} {k n L : ℕ} {X Y : ℕ → ℝ}

theorem distance (hk : Fine k r) (hx : Point x) (h : Close r L x X)
    {i : ℕ} (hi : L ≤ i) : |series k x i-X i| ≤ 2*r := by
  have hh := h i hi
  rw [abs_sub_comm] at hh
  exact (abs_sub_le _ _ _).trans ((add_le_add (hk.stream hx i) hh).trans_eq (by ring))

theorem windows (hk : Fine k r) (hr : 0 < r) (he : 0 ≤ horizon ε)
    (hx : Point x) (hy : Point y) (hn : 0 < n) (hb : (k:ℝ)+L ≤ r*n)
    (h : Fits (weight ε n) (3*r) (Finset.range (n-(k-1))) (series k x) (series k y))
    (ha : Close r L x X) (hc : Close r L y Y) :
    Fits (weight ε n) (8*r) (Finset.range n) X Y := by
  let K := Finset.Ico L (n-(k-1))
  have hi : K ⊆ Finset.range (n-(k-1)) :=
    fun _ i => Finset.mem_range.mpr (Finset.mem_Ico.mp i).2
  have hj : K ⊆ Finset.range n := hi.trans (Finset.range_mono (Nat.sub_le ..))
  have hc' : ((Finset.range n).card:ℝ) ≤ n := by rw [Finset.card_range]
  have hu : ((Finset.range (n-(k-1))).card:ℝ) ≤ n := by
    rw [Finset.card_range]; exact_mod_cast Nat.sub_le ..
  have hh : (n:ℝ) - K.card ≤ r*n := by
    rw [sub_le_iff_le_add]
    refine le_trans ?_ (add_le_add_left hb _)
    unfold K
    rw [Nat.card_Ico]
    exact_mod_cast (by omega : n ≤ k+L+(n-(k-1)-L))
  rw [show (8:ℝ)*r = 3*r+2*(2*r)+r by ring]
  exact h.transfer (weight_unit he n) hi hj hu hc' (by positivity) hh (by positivity)
    (fun _ hi => distance hk hx ha (Finset.mem_Ico.mp hi).1)
    (fun _ hi => distance hk hy hc (Finset.mem_Ico.mp hi).1)

theorem removed (h : Fits (weight ε n) (8*r) (Finset.range n) X Y)
    (hs : r < 1) (he : 0 ≤ horizon ε) (hn : 0 < n)
    {I : Finset ℕ} (hI : I ∈ keep r n) :
    0 < (I.card:ℝ) ∧ Fits (weight ε n) (9*r) I X Y := by
  obtain ⟨hi,hj⟩ := kept.mp hI
  have hp : 0 < (I.card:ℝ) := by
    linarith only [hj,mul_lt_of_lt_one_left (by positivity : 0 < (n:ℝ)) hs]
  rw [show 9*r = 8*r+r by ring]
  exact ⟨hp,h.restrict (weight_unit he n) hi (by rw [Finset.card_range]; positivity)
    (by rwa [Finset.card_range])⟩

end
end Tidal.Percentile
