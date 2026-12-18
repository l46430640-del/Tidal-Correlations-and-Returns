import Tidal.Sharp.Model

open Set Filter Topology Real
namespace Tidal.Sharp
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse Spectral
open scoped Classical

variable {ι : Type} {s : Scale ι} {b : ι → ℝ}

/-- Evaluate the true cubic at a model root. The other two factors have
nonzero residues, so passing to individual roots loses no exponent. -/
theorem root {I J A B u v w f g k : ι → ℂ} {x y z : Z s.K}
    (hu : CRead s u x) (hv : CRead s v y) (hw : CRead s w z)
    (hf : CRead s f x) (hd : Simple x y z)
    (hi : CFast s b (fun i => I i-A i)) (hj : CFast s b (fun i => J i-B i))
    (hr : ∀ i, Split (I i) (J i) (u i) (v i) (w i))
    (hm : ∀ i, Split (A i) (B i) (f i) (g i) (k i)) :
    Close s b u f x := by
  have hp : CFast s b (fun i => (u i-f i)*(f i-v i)*(f i-w i)) := by
    apply ((hi.mul hf).add hj).congr
    filter_upwards with i
    have h := (hm i).left
    unfold Root at h
    linear_combination h - (hr i).factor (f i)
  have hu' := hp.cancel (hf.sub hw) (sub_ne_zero.mpr hd.xz)
  exact ⟨hu,hf,hu'.cancel (hf.sub hv) (sub_ne_zero.mpr hd.xy)⟩

variable {a : ι → Train} {j : ι → ℕ} {C : ℝ} {x : Core s.K} {t θ : ι → ℝ}
variable {n D h z : s.K}

structure Modes (s : Scale ι) (a : ι → Train) (j : ι → ℕ) (x : Core s.K)
    (t θ : ι → ℝ) (h z : s.K) (b : ι → ℝ) (u v w : ι → ℂ) : Prop where
  split : Decomposition (atPoint a t θ) u v w
  mid : Close s b u (fun i => middle (start a j i) (atPoint a t θ i)) (leading x.H x.P h z x.α x.β)
  low : Close s b v (fun i => small (start a j i) (atPoint a t θ i)) (side x.H x.P h z x.β)
  high : Close s b w (fun i => large (start a j i) (atPoint a t θ i)) (side x.H x.P h z x.α)

theorem approximate (e : Epoch s a j C) (m : Anchor s a j x)
    (ht : ∀ᶠ i in s.u, Window (a i) (j i) (t i) C)
    (M : Sample s (atPoint a t θ) n x.H D x.P h z) (hz : z ≠ 0) :
    ∃ u v w, Modes s a j x t θ h z (rate s a j t) u v w := by
  obtain ⟨u,v,w,hs,hu,hv,hw⟩ := modes M m.sweep
  have hd := distinct m.sweep M.unit_sq hz
  obtain ⟨hi,hj⟩ := coefficients e m ht M
  obtain ⟨hf,hg,hk⟩ := read_models m M
  have hm := fun i => model (start a j i) (atPoint a t θ i)
  exact ⟨u,v,w,hs,root hu hv hw hf hd hi hj hs hm,
    root hv hw hu hg hd.rotate.rotate hi hj (fun i => (hs i).cycle) (fun i => (hm i).cycle),
    root hw hu hv hk hd.rotate hi hj (fun i => (hs i).cycle.cycle) (fun i => (hm i).cycle.cycle)⟩

end
end Tidal.Sharp
