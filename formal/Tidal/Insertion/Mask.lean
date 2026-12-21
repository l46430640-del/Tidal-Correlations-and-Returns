import Tidal.Insertion.Dilation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Insertion
noncomputable section
open scoped NNReal

open Real Quadrature Reduced
open scoped ContDiff ENat
variable {g G W : World} {P L t A B E c x y z r d ε F κ θ : ℝ} {o : Turn.Orbit}
  {k j : ℕ} {p : Weaver.Point} {m : Pilot.Charge} {u v : Collar.Piece}
def mask (P d x : ℝ) :=
  smoothTransition ((x-d/2)/(d/2))*smoothTransition ((P-x-d/2)/(d/2))

theorem mask_smooth (P d : ℝ) : ContDiff ℝ ∞ (mask P d) := by unfold mask; fun_prop

theorem plateau (hd : 0 < d) (hx : x ∈ Ioo d (P-d)) : mask P d x = 1 := by
  unfold mask
  rw [smoothTransition.one_of_one_le (by rw [le_div_iff₀ (half_pos hd)]; linarith [hx.1]),
    smoothTransition.one_of_one_le (by rw [le_div_iff₀ (half_pos hd)]; linarith [hx.2]),one_mul]

theorem off (hd : 0 < d) (hx : x ∉ Ioo (d/2) (P-d/2)) : mask P d x = 0 := by
  unfold mask
  by_cases h : x ≤ d/2
  · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h) (by positivity)),zero_mul]
  have hu := not_lt.mp fun hh => hx ⟨lt_of_not_ge h,hh⟩
  rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith : P-x-d/2 ≤ 0) (by positivity)),mul_zero]

theorem nested (hd : 0 < d) (hx : mask P d x ≠ 0) :
    mask P (d/2) =ᶠ[𝓝 x] fun _ => 1 :=
  (isOpen_Ioo.eventually_mem (not_not.mp (mt (off hd) hx))).mono fun _ hy =>
    plateau (half_pos hd) hy

theorem exterior (hd : 0 < d) (hx : x ∉ Ioo (d/8) (P-d/8)) :
    ∀ᶠ y in 𝓝 x, mask P d y = 0 ∧ mask P (d/2) y = 0 := by
  have he : x ∈ (Icc (d/4) (P-d/4))ᶜ := by
    intro h; exact hx ⟨by linarith [h.1],by linarith [h.2]⟩
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds he] with y hy
  constructor
  · exact off hd (fun h => hy ⟨by linarith [h.1],by linarith [h.2]⟩)
  exact off (half_pos hd) (fun h => hy ⟨by linarith [h.1],by linarith [h.2]⟩)

end
end Tidal.Insertion
