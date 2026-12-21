import Tidal.Paths.Transfer
import Tidal.Paths.Range

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

open Replica
variable {s : Model} {r : Reference} {γ : Route} {u v E : ℝ} {J : Set ℝ}

variable {y z : ℝ} {g : ℝ → ℝ}

variable {p q ρ : ℝ}

theorem single {E : Set ℝ} (he : Latitude.Frequency E log d)
    (hm : AtMost E f d) (hd : 0 < d) (hf : ∀ᶠ t in atTop, 0 < f t) :
    ∀ᶠ a in atTop, ∀ L, Tendsto (fun t => ((E ∩ Ico a t).ncard:ℝ)/f t) atTop (𝓝 L) →
      L/d ∈ Icc (0:ℝ) 1 ∧ Tendsto (fun t => log t/f t) atTop (𝓝 (L/d)) := by
  filter_upwards [he,hm] with a ha hu L hL
  have hn : 0 ≤ L := ge_of_tendsto hL (hf.mono fun _ ht => div_nonneg (by positivity) ht.le)
  have hl : L ≤ d := by
    by_contra! ho
    obtain ⟨b,hb,hb'⟩ := exists_between ho
    obtain ⟨_,h₁,h₂⟩ := ((hu b hb).and (hL.eventually (lt_mem_nhds hb'))).exists
    exact h₁.not_gt h₂
  refine ⟨⟨div_nonneg hn hd.le,(div_le_one hd).mpr hl⟩,(hL.div ha hd.ne').congr' ?_⟩
  filter_upwards [ha.eventually (lt_mem_nhds hd),hf,eventually_gt_atTop (1:ℝ)] with t ht hy h₁
  have hi : ((E ∩ Ico a t).ncard:ℝ) ≠ 0 := by
    intro h
    simp only [h,zero_div,lt_self_iff_false] at ht
  have hl' := log_pos h₁
  rw [Pi.div_apply]
  field_simp

theorem Route.Runs.single (h : γ.Runs s a) (hh : StrictMonoOn (γ.length s a) (Ici a)) (hc : Cylinder s r E J)
    (hs : Generic.Survey r.o C) (hj : IsCompact J) (ho : ∀ y ∈ J, sin (r.angle y) ≠ 0)
    (hv : ∀ᶠ i in atTop, γ.x i ∈ J) (hw : 0 < c) (hu : 1 ≤ u) (huv : u < v) {B : Set ℝ}
    (hB : Ioo u v ⊆ B) (hB' : B ⊆ Icc u v) :
    ∀ᶠ t₀ in atTop, ∀ L, Tendsto (fun t =>
      ((bin s (γ.label a) B ∩ Ico t₀ t).ncard:ℝ)/Records.proper (γ.remaining s a) c t)
        atTop (𝓝 L) → ∃ ρ ∈ Icc (0:ℝ) 1,
          L = 6*(log v-log u)/π^2*ρ ∧ Rates s a γ ρ := by
  have hd : 0 < 6*(log v-log u)/π^2 :=
    div_pos (mul_pos (by norm_num) (sub_pos.mpr (log_lt_log (zero_lt_one.trans_le hu) huv)))
      (sq_pos_of_pos pi_pos)
  have hf := h.limit_zero hh
  have he := (h.record hc hs hj ho hv).1.area
  have hx := Paths.single (he u v hu huv.le _ hB hB') (h.upper hh hc hs hj ho hv hw hu huv.le hB hB')
    hd (positive hf hw)
  filter_upwards [hx] with t₀ ht L hL
  obtain ⟨hp,hq⟩ := ht L hL
  exact ⟨_,hp,(mul_div_cancel₀ _ hd.ne').symm,
    fun _ hk _ _ hu hv B hB hB' => rescale hf hw hk hq (he _ _ hu hv B hB hB')⟩

theorem Timelike.single (h : Timelike γ s a) (hc : Cylinder s r E J)
    (hs : Generic.Survey r.o C) (hj : IsCompact J) (ho : ∀ y ∈ J, sin (r.angle y) ≠ 0)
    (hv : ∀ᶠ i in atTop, γ.x i ∈ J) (hw : 0 < c) (hu : 1 ≤ u) (huv : u < v) {B : Set ℝ}
    (hB : Ioo u v ⊆ B) (hB' : B ⊆ Icc u v) :
    ∀ᶠ t₀ in atTop, ∀ L, Tendsto (fun t =>
      ((bin s (γ.label a) B ∩ Ico t₀ t).ncard:ℝ)/Records.proper (γ.remaining s a) c t)
        atTop (𝓝 L) → ∃ ρ ∈ Icc (0:ℝ) 1,
          L = 6*(log v-log u)/π^2*ρ ∧ Rates s a γ ρ :=
  h.toRuns.single h.clock hc hs hj ho hv hw hu huv hB hB'

end
end Tidal.Paths
