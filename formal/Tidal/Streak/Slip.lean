import Tidal.Streak.Reports

open Set Filter Topology Real
namespace Tidal.Streak
noncomputable section
open BianchiIX Crossover Letter MeasureTheory
open scoped Classical

variable {U V : ℕ → Bool} {R H : ℕ → ℕ} {i w : ℕ}

/-- A block of w equal lengths and w+1 opposite bits. Dropping the
opposite endpoints in either order gives w exact matches. -/
def Slip (U V : ℕ → Bool) (R H : ℕ → ℕ) (i w : ℕ) :=
  Scan.initial U V = i ∧
  (∀ k ≤ w, U (i+k) ≠ V (i+k)) ∧
  ∀ k < w, R (i+k) = 2 ∧ H (i+k) = 2 ∧
    U (i+k+1) = V (i+k) ∧ V (i+k+1) = U (i+k)

theorem Burst.slip {q : ℕ → ℝ} {ε s : ℝ} (b : Burst q U V R H ε i s)
    (h : w ≤ duration s) : Slip U V R H i w := by
  have hh := (Nat.add_le_add_left h i).trans b.window.2.1
  refine ⟨b.window.1,fun k hk => b.run.1 _ ⟨by omega,by omega⟩,?_⟩
  intro k hk
  obtain ⟨hr,hd,hu,hv⟩ := b.run.2 (i+k) ⟨by omega,by omega⟩
  have he := b.run.1 (i+k) ⟨by omega,by omega⟩
  rw [hu,hv]
  have h' : ∀ a b : Bool, a ≠ b → (!a) = b := by decide
  exact ⟨hr,hd,h' _ _ he,h' _ _ he.symm⟩

theorem Law.slip {E D : Set ℝ} {l : ℝ} {q : ℕ → ℝ}
    {V : E → ℕ → Bool} {H : E → ℕ → ℕ} (h : Law E l q U R V H)
    (hd : RightFull D) (B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ᶠ i in atTop, ∃ ε ∈ D, ε ∈ Ioo 0 δ ∧ ∃ e : l+ε ∈ E,
      Slip U (V ⟨_,e⟩) R (H ⟨_,e⟩) i (duration (level 1 ε+B)) :=
  (h.lower D hd B δ hδ).mono fun _ ⟨ε,he,hi,hl,hb⟩ => ⟨ε,he,hi,hl,hb.slip le_rfl⟩

/-- The local laws on the uniform pieces hold at almost every rate
in the whole selected fibre, not just on one compact subset. -/
theorem full_fibre {u : Flux.Base} {C σ : ℝ} {S : Set ℝ}
    (h : Selection.Family C σ u) (hs : S ⊆ Selection.selected C σ u)
    (hm : MeasurableSet S) :
    ∀ᵐ l ∂volume.restrict S, ∃ E ⊆ S, l ∈ E ∧ Echo.Uniform E (Selection.record u) ∧
      Sharp E (Selection.record u) l := by
  obtain ⟨U,hu,hr,ha⟩ := Watch.cover
  let E (n : ℕ) := S ∩ Selection.record u ⁻¹' U n
  have hf := Selection.measurable_record u
  have he (n : ℕ) : MeasurableSet (E n) := hm.inter (hf (hu n))
  have hw (n : ℕ) : Echo.Uniform (E n) (Selection.record u) := by
    apply Echo.of_section h (inter_subset_left.trans hs)
    have hb : Selection.record u '' E n ⊆ U n := image_subset_iff.mpr inter_subset_right
    refine ⟨fun _ hx => (hr n).point _ (hb hx),fun d hd => ?_⟩
    obtain ⟨K,hK,hk⟩ := (hr n).blocks d hd
    exact ⟨K,hK,hk.mono fun _ hn _ hx => hn _ (hb hx)⟩
  have ht (n : ℕ) := (ae_restrict_iff' (he n)).mp (sharp (hw n) (he n) hf)
  filter_upwards [ae_restrict_mem hm,(Watch.restrict h.fiber hs hm).pull ha,
    ae_restrict_of_ae (ae_all_iff.mpr ht)] with l hl h₁ h₂
  obtain ⟨n,hn⟩ := h₁
  exact ⟨E n,inter_subset_left,⟨hl,hn⟩,hw n,h₂ _ ⟨hl,hn⟩⟩

/-- The finite repair does not extend to the two infinite histories,
even at arbitrary fixed offsets. -/
theorem shifted {A C x y : ℝ} {b : Logbook A C x} {c : Logbook A C y}
    (h : Separated b c) (a d : ℕ) :
    Tendsto (Scan.fraction (fun i => b.word (i+a)) (fun i => c.word (i+d))) atTop (𝓝 (1/2)) ∧
    ∃ᶠ i in atTop, b.word (i+a) ≠ c.word (i+d) := by
  have ht := (h.frequencyLimit false true a d).add (h.frequencyLimit true false a d)
  rw [show (1:ℝ)/4+1/4 = 1/2 by norm_num] at ht
  have hu : Tendsto (Scan.fraction (fun i => b.word (i+a)) (fun i => c.word (i+d)))
      atTop (𝓝 (1/2)) := by
    apply ht.congr fun n => ?_
    simp only [frequency,Scan.fraction,div_eq_inv_mul,← mul_add,← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Bool.eq_false_or_eq_true (b.word (i+a)) with e|e <;>
      rcases Bool.eq_false_or_eq_true (c.word (i+d)) with f|f <;> simp [e,f]
  refine ⟨hu,?_⟩
  by_contra! hf
  have hz : Tendsto (fun i => if b.word (i+a) ≠ c.word (i+d) then (1:ℝ) else 0) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hf.mono fun _ hi => by simp [hi])
  exact (by norm_num : (1:ℝ)/2 ≠ 0) (tendsto_nhds_unique hu (by
    apply hz.cesaro.congr
    intro n
    simp only [Scan.fraction,div_eq_inv_mul]))

end
end Tidal.Streak
