import Tidal.Sheets.Index

open Set Filter Topology Real
namespace Tidal.Sheets
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse
open scoped Classical ContDiff

/-! The derivative of the imaginary part detects both cuts. Its
kernel has no causal direction in the entire quotient light cone. -/

variable {o : Orbit} {x t v δ : ℝ} {a : Train} {j : ℕ} {b : Bool}

def gradient (o : Orbit) (t x : ℝ) := fderiv ℝ (channel o) (x,t)

theorem regular_channel (ht : o.a < t) (hi : quad (data (pose o t x)) ≠ 0) :
    ContDiffAt ℝ ∞ (channel o) (x,t) :=
  Complex.imCLM.contDiff.contDiffAt.comp _ (regular_value ht hi)

theorem timelike (h : Verified a j δ) (hx : δ ≤ |sin x|) (ht : a.o.a < t)
    (he : face a j b x t) (hv : |v| ≤ 1) : gradient a.o t x (a.o.R t*v,1) ≠ 0 := by
  let θ := line a.o t x v
  have hθ := dline ht.le t x v
  have hu : θ t = x := line_origin ..
  obtain ⟨hi,hc,_⟩ := h.point t x v he.1 hx hv
  have hn : (velocity (pose a.o t x) v).im ≠ 0 := by
    rcases hc (.inl (event_of_cut he.2)) with hs|hs
    · exact right_ne_zero_of_mul hs.2.1.ne'
    exact right_ne_zero_of_mul hs.2.1.ne
  have hh : HasFDerivAt (channel a.o) (gradient a.o t x) (θ t,t) := by
    rw [hu]
    exact ((regular_channel ht hi).differentiableAt (by simp)).hasFDerivAt
  have hd : HasDerivAt (fun u => (S (pose a.o u (θ u))).im)
      (gradient a.o t x (a.o.R t*v,1)) t :=
    hh.comp_hasDerivAt (f := fun u => (θ u,u)) t (hθ.prodMk (hasDerivAt_id t))
  rw [← hu] at hi hn
  exact (hd.unique (imag_deriv (dS ht.le hθ hi))).trans_ne hn

theorem invertible (L : ℝ →L[ℝ] ℝ) (hL : L 1 ≠ 0) : L.IsInvertible := by
  have hh (r : ℝ) : L r = r * L 1 := by simpa using L.map_smul r (1:ℝ)
  have hi : Function.Injective L := by
    intro x y hxy
    rw [hh x,hh y] at hxy
    exact mul_right_cancel₀ hL hxy
  have hs : Function.Surjective L :=
    fun y => ⟨y/L 1,by rw [hh,div_mul_cancel₀ _ hL]⟩
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs),rfl⟩

end
end Tidal.Sheets
