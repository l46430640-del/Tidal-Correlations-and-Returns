import Tidal.Sheets.Normal

open Set Filter Topology Real
namespace Tidal.Sheets
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse
open scoped Classical ContDiff

/-! The global graph is the local implicit solution with prescribed
real part. This works on the open set away from the polar labels. -/

variable {a : Train} {j : ℕ} {δ t x : ℝ} {b : Bool}

private theorem same_side {z : ℂ} (h : cut b z) :
    ∀ᶠ w in 𝓝 z, w.im = 0 → cut b w := by
  cases b
  · exact (Complex.continuous_re.continuousAt.eventually
      (gt_mem_nhds (show z.re < 0 from h.2))).mono fun _ hw he => ⟨he,hw⟩
  exact (Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (show 1 < z.re from h.2))).mono fun _ hw he => ⟨he,hw⟩

theorem local_root (h : Verified a j δ) (hx : δ ≤ |sin x|) (he : face a j b x t)
    (ht : a.o.a < t) : ∃ f : ℝ → ℝ, f x = t ∧ ContDiffAt ℝ ∞ f x ∧
      ∀ᶠ y in 𝓝 x, cut b (value a.o (y,f y)) := by
  have hi := (h.point _ _ 0 he.1 hx (by simp)).1
  have hs := regular_channel ht hi
  have hm : (fderiv ℝ (channel a.o) (x,t) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    apply invertible
    change gradient a.o t x (0,1) ≠ 0
    simpa only [mul_zero] using timelike (v := 0) h hx ht he (by simp)
  have hn : (∞:ℕ∞ω) ≠ 0 := by simp
  let f := hs.implicitFunction hn hm
  have hf : f x = t := hs.implicitFunction_apply_self hn hm
  have hd : ContDiffAt ℝ ∞ f x := hs.contDiffAt_implicitFunction hn hm
  refine ⟨f,hf,hd,?_⟩
  have hc : Tendsto (fun y => (y,f y)) (𝓝 x) (𝓝 (x,t)) := by
    rw [← hf]
    exact tendsto_id.prodMk_nhds hd.continuousAt
  have ha := ((regular_value ht hi).continuousAt.tendsto.comp hc).eventually
    (same_side (z := value a.o (x,t)) he.2)
  filter_upwards [ha,hs.eventually_apply_implicitFunction hn hm] with y hy hz
  exact hy (hz.trans he.2.1)

variable (h : Verified a j δ) (p : present a j b)
include h p

theorem smooth_time (hx : δ < |sin x|) : ContDiffAt ℝ ∞ (time a j b) x := by
  have hh := interior h p hx.le
  obtain ⟨f,hf,hd,hc⟩ := local_root h hx.le (occurrence h p hx.le) ((start_le _ _).trans_lt hh.1)
  refine hd.congr_of_eventuallyEq ?_
  have he : f x ∈ Ioo (beginAt a j) (crest a j) := hf.symm ▸ hh
  filter_upwards [hc,hd.continuousAt.eventually (isOpen_Ioo.mem_nhds he),
    continuous_sin.abs.continuousAt.eventually (lt_mem_nhds hx)] with y hy hu hz
  exact ((face_iff h p hz.le).mp ⟨Ioo_subset_Icc_self hu,hy⟩).symm

theorem smooth (hx : δ < |sin x|) : ContDiffAt ℝ ∞ (graph a j b) x :=
  (regular_epoch ((start_le _ _).trans_lt (interior h p hx.le).1)).comp x (smooth_time h p hx)

end
end Tidal.Sheets
