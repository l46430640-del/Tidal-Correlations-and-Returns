import Tidal.Crossover.Density
import Tidal.Crossover.Slices

open Set Filter Topology Real
namespace Tidal.Crossover
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

/-! The full-density set can enforce any additional conull pair law.
The same set works simultaneously at every accuracy. -/

def shifted (x y : ℝ) (k : ℕ) := moves k k (x,y)

structure Track (x : ℝ) (y : ℝ → ℝ) (D : Set ℝ) : Prop where
  base : Base x
  positive : D ⊆ Ioi 0
  full : RightFull D
  common : ∀ᶠ ε in 𝓝[D] 0, Agree (depth x ε) x (y ε) ∧ Bits x (y ε) (depth x ε+1)
  blocks : ∀ j, ∃ η > 0, ∃ B > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ u : Trial,
    span B (depth x ε) ≤ u.N → u.p = shifted x (y ε) (depth x ε) →
    u.holes ≤ η*u.N → Fair j u

theorem Track.tail {x : ℝ} {Y : ℝ → ℝ} {D : Set ℝ} (h : Track x Y D) (j : ℕ) :
    ∃ B > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ n ≥ span B (depth x ε),
      |diagSum error (shifted x (Y ε) (depth x ε)) n| ≤ tol j * n := by
  obtain ⟨η,hη,B,hB,hf⟩ := h.blocks j
  refine ⟨B,hB,?_⟩
  filter_upwards [hf] with ε he n hn
  exact (he (entire _ n) hn rfl
    (by rw [entire_holes]; exact mul_nonneg hη.le (Nat.cast_nonneg _))).uncut

variable {E D : Set ℝ} {z : ℝ → ℝ} {K L l : ℝ} {U : ℕ → Set Pair}

def holes (E : Set ℝ) (z : ℝ → ℝ) (l : ℝ) (U : ℕ → Set Pair) (k : ℕ) :=
  (fun ε => l+ε) ⁻¹' (z ⁻¹' (cyl (z l) k ∩ (gaussMap^[k] ⁻¹' slice U k (z l))) ∩ E)

theorem hole_bound (f : Fiber E z K) (h : Schedule U) {k : ℕ}
    (hs : phase (slice U k (z l)) ≤ ENNReal.ofReal (1/size k^14)) :
    volume (holes E z l U k) ≤ ENNReal.ofReal (floorSize (z l) k*(2*K*(1/size k^5))) := by
  have hm : MeasurableSet (slice U k (z l)) := measurable_prodMk_left (h.meas k)
  have hc : MeasurableSet (cyl (z l) k) := measurableSet_gaussCylinder _
  have he := on_cylinder (word (z l) k) (slice U k (z l))
  rw [Measure.map_apply (measurable_gaussMap.iterate _) hm,Measure.restrict_apply' (measurableSet_gaussCylinder _),
    inter_comm,Measure.smul_apply,smul_eq_mul] at he
  unfold holes
  rw [measure_preimage_add,← Measure.restrict_apply' f.domain,← Measure.map_apply_of_aemeasurable
    f.map (hc.inter ((measurable_gaussMap.iterate _) hm))]
  refine (f.domination _).trans ?_
  rw [Measure.smul_apply,smul_eq_mul]
  have hv : phase (cyl (z l) k) ≤ ENNReal.ofReal (len (z l) k) :=
    (Measure.restrict_apply_le ..).trans_eq (length ..)
  refine (mul_le_mul_right (he.trans (mul_le_mul'
    (mul_le_mul_right hv 2) hs)) _).trans_eq ?_
  have hp := size_pos k
  have hl := len_pos (z l) k
  rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul f.constant]
  congr 1
  unfold floorSize
  field_simp

theorem tracks (f : Fiber E z K) (hu : ∀ l ∈ E, ∀ l' ∈ E, |z l-z l'| ≤ L*|l-l'|)
    {P : Pair → Prop} (hp : ∀ᵐ p ∂area, P p) :
    ∀ᵐ l ∂volume.restrict E, l ∈ E ∧ ∃ D, MeasurableSet D ∧
      (∀ ε ∈ D, l+ε ∈ E ∧ P (z l,z (l+ε))) ∧ Track (z l) (fun ε => z (l+ε)) D := by
  obtain ⟨U,hU⟩ := schedule
  filter_upwards [f.transfer hp,f.pull base_ae,f.pull hU.slices] with l hl hx hs
  obtain ⟨hl,D,hm,hD,hd,ht⟩ := hl
  have hk := f.constant
  have hn (k : ℕ) : 0 ≤ 2*K*(1/size k^5) := by have := size_pos k; positivity
  obtain ⟨F,hF,hf,hr,ho⟩ := trim (floor_pos (z l)) hn ((inverse_powers (by decide)).mul_left _)
    (hs.mono fun _ h => hole_bound f hU h) hd hm
  have hpos := hF.trans hD
  have hle := nhdsWithin_mono 0 hpos
  have hcommon : ∀ᶠ ε in 𝓝[F] 0, Agree (depth (z l) ε) (z l) (z (l+ε)) ∧
      Bits (z l) (z (l+ε)) (depth (z l) ε+1) := by
    filter_upwards [self_mem_nhdsWithin,(hx.prefix L).filter_mono hle] with ε hε he
    have hmem := (ht _ (hF hε)).1
    apply he _ (f.image _ hmem)
    simpa only [sub_add_cancel_left,abs_neg,abs_of_pos (show 0 < ε from hpos hε)] using hu _ hl _ hmem
  refine ⟨hl,F,hf,fun _ he => ht _ (hF he),hx,hpos,hr,hcommon,?_⟩
  intro j
  obtain ⟨η,hη,B,hB,hb⟩ := hU.tests j
  refine ⟨η,hη,B,hB,?_⟩
  have ha := (depth_top (z l)).mono_left hle
  filter_upwards [ha.eventually ho,ha.eventually hb,self_mem_nhdsWithin,
    hx.scale.filter_mono hle,hcommon] with ε h1 h2 hε h3 h4
  refine not_exceptional fun hu' => h1 _ hε h3.large ?_
  have hc := (show Point (z (l+ε)) from f.image _ (ht _ (hF hε)).1).mem (depth (z l) ε)
  unfold cyl at hc
  rw [← same_word.mp h4.1] at hc
  exact ⟨⟨hc,h2 hu'⟩,(ht _ (hF hε)).1⟩

end
end Tidal.Crossover
