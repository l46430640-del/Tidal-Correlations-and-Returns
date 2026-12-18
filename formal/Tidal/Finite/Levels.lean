import Tidal.Pulse.Uniform

open Set Filter Topology Real
namespace Tidal.Finite
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse
open scoped Classical

structure CoreLimit {ι : Type} (l : Filter ι) (x : ι → Core ℝ) (y : Core ℝ) : Prop where
  H : Tendsto (fun i => (x i).H) l (𝓝 y.H)
  P : Tendsto (fun i => (x i).P) l (𝓝 y.P)
  r : Tendsto (fun i => (x i).r) l (𝓝 y.r)
  base : y.Valid

theorem square : 2*Flux.cutLevel^2 = 1 := by
  rw [Flux.cutLevel,div_pow,one_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem valid {a : Train} {C : ℝ} (e : Controlled a C) (j : ℕ) : (origin a j).Valid := by
  obtain ⟨hr,hu⟩ := a.observed j
  have gap {z : ℝ} (h : 1 ≤ a.T j * |a.r j-z|) : a.r j ≠ z := by
    intro he
    norm_num [he] at h
  refine ⟨Timing.Chain.energy_pos _,a.vpos j,hr,hu,gap (e.branch j),?_,
    (phase_eq (a.vpos j) (a.vlt j)).2.2⟩
  intro h
  exact gap (e.margin j) ((sq_eq_sq₀ hr.le (by unfold Flux.cutLevel; positivity)).mp
    (mul_left_cancel₀ two_ne_zero (h.trans square.symm)))

variable {ι : Type} {l : Filter ι} {x : ι → Core ℝ} {y : Core ℝ}

theorem same_side {f : ι → ℝ} {b c : ℝ} (h : Tendsto f l (𝓝 b)) (hn : b ≠ c) :
    ∀ᶠ i in l, c < f i ↔ c < b := by
  rcases lt_or_gt_of_ne hn with hl|hl
  · exact (h.eventually (gt_mem_nhds hl)).mono fun _ hi => iff_of_false (not_lt.mpr hi.le) hl.not_gt
  exact (h.eventually (lt_mem_nhds hl)).mono fun _ hi => iff_of_true hi hl

namespace CoreLimit
variable (h : CoreLimit l x y)
include h

theorem half : ∀ᶠ i in l, 1/2 < (x i).r ↔ 1/2 < y.r := same_side h.r h.base.branch

theorem level : ∀ᶠ i in l, Flux.cutLevel < (x i).r ↔ Flux.cutLevel < y.r :=
  same_side h.r fun he => h.base.margin (by rw [he,square])

theorem coord {f : ι → ℝ} {c : ℝ} (hf : Tendsto f l (𝓝 c)) :
    Tendsto (fun i => (x i).y (f i)) l (𝓝 (y.y c)) :=
  (h.P.mul hf).div (h.H.const_mul 2) (mul_pos two_pos h.base.pos).ne'

theorem levels :
    Tendsto (fun i => (x i).mid) l (𝓝 y.mid) ∧ Tendsto (fun i => (x i).stop) l (𝓝 y.stop) := by
  have hk : Tendsto (fun i => (x i).k) l (𝓝 y.k) :=
    h.P.abs.div (h.H.const_mul 2) (mul_pos two_pos h.base.pos).ne'
  have ha : Tendsto (fun i => (x i).α) l (𝓝 y.α) :=
    (tendsto_const_nhds.div h.r h.base.lower.ne').mul hk
  have hb : Tendsto (fun i => (x i).β) l (𝓝 y.β) := h.r.mul hk
  have center {f : ι → ℝ} {c : ℝ} (hf : Tendsto f l (𝓝 c)) (hc : c < 1) :
      Tendsto (fun i => Pencil.center (x i).α (x i).β (f i)) l (𝓝 (Pencil.center y.α y.β c)) :=
    ((tendsto_const_nhds.add ((ha.const_mul 4).mul hb)).sub hf).div
      (tendsto_const_nhds.sub (hf.const_mul 2)) (by linarith)
  have hs := h.base.sweep
  have hf := center ha (by linarith only [hs.sum,hs.positive])
  have hl := center hb (by linarith only [hs.sum,hs.positive,hs.gaps.1,hs.gaps.2])
  exact ⟨(hf.add (hl.min hk)).div_const 2,(hl.add hk).div_const 2⟩

theorem endTest {f : ι → ℝ} {c : ℝ} (hf : Tendsto f l (𝓝 c)) (e : Pulse.endTest y c) :
    ∀ᶠ i in l, Pulse.endTest (x i) (f i) := by
  obtain ⟨hm,hs⟩ := h.levels
  have hu := h.coord hf
  have he : ∀ᶠ i in l, 1/2 < (x i).r → (x i).mid < (x i).stop ∧ (x i).stop < (x i).y (f i) := by
    by_cases hb : 1/2 < y.r
    · have h1 := e.2.2 hb
      filter_upwards [hm.eventually_lt hs h1.1,hs.eventually_lt hu h1.2] with i hi hj _
      exact ⟨hi,hj⟩
    filter_upwards [h.half] with i hi h'
    exact (hb (hi.mp h')).elim
  exact (hm.eventually (lt_mem_nhds e.1)).and ((hm.eventually_lt hu e.2.1).and he)

end CoreLimit

end
end Tidal.Finite
