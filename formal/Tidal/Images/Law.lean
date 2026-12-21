import Tidal.Images.Partition

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Images
noncomputable section
open scoped NNReal

open Real Shadow Polarity
open scoped Classical
variable {a : Train} {r g A : ℕ → ℝ} {f : ℝ → ℝ} {P : ℕ → Prop}
  {B : Set ℝ} {ε c u v w x y d m C : ℝ}

def mean (r : ℕ → ℝ) (B : Set ℝ) (g : ℕ → ℝ) (n : ℕ) :=
  sum (fun i => r i ∈ B) g n/Polarity.all (fun i => r i ∈ B) n

theorem Histogram.average (h : Histogram A r) (hu : 1 ≤ u) (hv : u < v)
    (hB : Bin u v B) (hf : ContinuousOn f (Icc u v)) (hg : ∀ ε > 0, Near r g f B ε) :
    Tendsto (mean r B g) atTop (𝓝 ((∫ x in u..v, f x / x)/(log v-log u))) := by
  have hl := sub_pos.mpr (log_lt_log (zero_lt_one.trans_le hu) hv)
  have hh : Tendsto (fun n => sum (fun i => r i ∈ B) g n/A n) atTop
      (𝓝 (∫ x in u..v, f x / x)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let d := (ε/2)/(4*(log v-log u))
    have hd : 0 < d := by unfold d; positivity
    filter_upwards [partition h hu hv hB hf hd (hg d hd)] with n hn
    rw [Real.dist_eq]
    refine hn.trans_lt ?_
    rw [mul_comm 4,mul_assoc,show d*(4*(log v-log u)) = ε/2 from
      div_mul_cancel₀ _ (by positivity)]
    exact half_lt_self hε
  apply (hh.div (h.mass hu hv hB) hl.ne').congr'
  filter_upwards [h.top.eventually (eventually_gt_atTop 0)] with n hn
  exact div_div_div_cancel_right₀ hn.ne' _ _

variable {X : Type*} [TopologicalSpace X] {G : ℝ → X} {Y : ℕ → X}

def Tracks (r : ℕ → ℝ) (Y : ℕ → X) (G : ℝ → X) (u v : ℝ) :=
  ∀ x ∈ Icc u v, ∀ p : ℕ → ℕ, Tendsto p atTop atTop →
    Tendsto (r ∘ p) atTop (𝓝 x) → Tendsto (Y ∘ p) atTop (𝓝 (G x))

theorem Tracks.test (h : Tracks r Y G u v) (hc : ContinuousOn G (Icc u v))
    (hB : B ⊆ Icc u v) {F : X → ℝ} (hF : Continuous F) (hε : 0 < ε) :
    Near r (F ∘ Y) (F ∘ G) B ε := by
  by_contra! hn
  change ¬ ∀ᶠ i in atTop, r i ∈ B → |(F ∘ Y) i-(F ∘ G) (r i)| ≤ ε at hn
  obtain ⟨p,hp,hg⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  have hh (n : ℕ) := Classical.not_imp.mp (hg n)
  obtain ⟨x,hx,q,hq,ht⟩ := isCompact_Icc.tendsto_subseq (x := r ∘ p)
    fun n => hB (hh n).1
  have h₁ := hF.continuousAt.tendsto.comp (h x hx (p ∘ q)
    (hp.tendsto_atTop.comp hq.tendsto_atTop) ht)
  have h₂ := hF.continuousAt.tendsto.comp ((hc x hx).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall fun n => hB (hh (q n)).1⟩))
  have he := (h₁.sub h₂).abs
  rw [sub_self,abs_zero] at he
  obtain ⟨n,hn⟩ := (he.eventually_lt_const hε).exists
  exact (hh (q n)).2 hn.le

/-- Pushforward by event count, for every continuous test. -/
theorem Tracks.law (h : Tracks r Y G u v) (hc : ContinuousOn G (Icc u v))
    (hr : Histogram A r) (hu : 1 ≤ u) (hv : u < v) (hB : Bin u v B)
    {F : X → ℝ} (hF : Continuous F) :
    Tendsto (mean r B (F ∘ Y)) atTop
      (𝓝 ((∫ x in u..v, F (G x)/x)/(log v-log u))) :=
  hr.average hu hv hB (hF.comp_continuousOn hc) fun _ hε => h.test hc hB.2 hF hε

end
end Tidal.Images
