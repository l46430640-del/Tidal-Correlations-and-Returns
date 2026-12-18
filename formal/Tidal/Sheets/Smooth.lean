import Tidal.Sheets.Passage
import Mathlib.Analysis.Calculus.ImplicitContDiff

open Set Filter Topology Real
namespace Tidal.Sheets
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse
open scoped Classical ContDiff

/-! The radial ODE implies regularity of all coefficients and of the
optical clock. Include H as a variable to avoid all divisions. -/

variable {o : Orbit} {t : ℝ}

structure Regular (o : Orbit) (m : ℕ∞ω) : Prop where
  R : ContDiffOn ℝ m o.R (Ioi o.a)
  s : ContDiffOn ℝ m o.s (Ioi o.a)
  p : ContDiffOn ℝ m o.p (Ioi o.a)
  n : ContDiffOn ℝ m o.n (Ioi o.a)
  φ : ContDiffOn ℝ m o.φ (Ioi o.a)
  H : ContDiffOn ℝ m o.h (Ioi o.a)

theorem regular (o : Orbit) : Regular o ∞ := by
  have hm (m : ℕ) : Regular o m := by
    induction m with
    | zero =>
      have hc {f g : ℝ → ℝ} (hd : ∀ t, o.a ≤ t → HasDerivAt f (g t) t) :
          ContDiffOn ℝ ((0:ℕ):ℕ∞ω) f (Ioi o.a) := by
        rw [Nat.cast_zero,contDiffOn_zero]
        exact fun t ht => (hd t (mem_Ioi.mp ht).le).continuousAt.continuousWithinAt
      exact ⟨hc (fun t ht => (o.flow t ht).hR),hc (fun t ht => (o.flow t ht).hs),
        hc (fun t ht => (o.flow t ht).hp),hc (fun t ht => (o.flow t ht).hn),
        hc (fun t ht => (o.flow t ht).hφ),hc (fun _ ht => o.dh ht)⟩
    | succ m ih =>
      have step {f g : ℝ → ℝ} (hd : ∀ t, o.a ≤ t → HasDerivAt f (g t) t)
          (hg : ContDiffOn ℝ m g (Ioi o.a)) : ContDiffOn ℝ (m.succ:ℕ∞ω) f (Ioi o.a) := by
        rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
        exact ⟨fun t ht => (hd t (mem_Ioi.mp ht).le).differentiableAt.differentiableWithinAt,
          by simp,hg.congr fun t ht => (hd t (mem_Ioi.mp ht).le).deriv⟩
      exact ⟨step (fun t ht => (o.flow t ht).hR) (ih.n.neg.mul ih.R),
        step (fun t ht => (o.flow t ht).hs) ih.p,
        step (fun t ht => (o.flow t ht).hp)
          ((((ih.R.pow 2).neg).mul ih.s.sinh).mul ih.s.cosh),
        step (fun t ht => (o.flow t ht).hn) (ih.φ.neg.div_const 2),
        step (fun t ht => (o.flow t ht).hφ)
          (((contDiffOn_const.mul ih.n).sub (contDiffOn_const.mul ih.H)).mul ih.φ),
        step (fun _ ht => o.dh ht) (((ih.R.mul ih.s.sinh).pow 2).neg.div_const 2)⟩
  exact ⟨contDiffOn_infty.mpr fun n => (hm n).R,contDiffOn_infty.mpr fun n => (hm n).s,
    contDiffOn_infty.mpr fun n => (hm n).p,contDiffOn_infty.mpr fun n => (hm n).n,
    contDiffOn_infty.mpr fun n => (hm n).φ,contDiffOn_infty.mpr fun n => (hm n).H⟩

theorem regular_epoch (ht : o.a < t) : ContDiffAt ℝ ∞ (epoch o) t := by
  suffices h : ContDiffOn ℝ ∞ (epoch o) (Ioi o.a) from h.contDiffAt (Ioi_mem_nhds ht)
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun _ h => (depoch (mem_Ioi.mp h).le).differentiableAt.differentiableWithinAt,
    (regular o).R.congr fun _ h => (depoch (mem_Ioi.mp h).le).deriv⟩

end
end Tidal.Sheets
