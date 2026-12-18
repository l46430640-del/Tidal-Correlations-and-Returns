import Tidal.Bell.Faithful
import Tidal.Assembly.Unscheduled

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Bell

variable {δ d C σ z B η β ε b c : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {l : S} {R J a : ℕ}

def AccurateDisplays (N : Assembly δ d C σ u S) (R : ℕ) (B η β : ℝ) (l : S) (ε : ℝ) (a : ℕ) :=
  Faithful R (u 0) C (Data.margin d) B η β (Selection.record u l) a ∧
  Faithful R (u 0) C (Data.margin d) B η β (Selection.record u (N.rate l ε)) a

/-- In any fixed radix and at any exponential rate below the entropy,
the entire digital readout eventually agrees with the ideal phase,
on one common set of changes. Both truncation and rounding are exact. -/
def Digital (N : Assembly δ d C σ u S) :=
  ∀ R : ℕ, 1 < R → ∀ β ∈ Ioo 0 h, ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S,
    let x : S := ⟨l,hl⟩
    ∃ D ⊆ N.changes x, MeasurableSet D ∧ RightFull D ∧ ∀ B : ℝ, ∀ η > (0:ℝ),
      ∀ᶠ a in atTop, ∀ ε, ε = 0 ∨ ε ∈ D → N.AccurateDisplays R B η β x ε a

theorem Aligned.digital (ha : N.Aligned v) (hd : 0 < Data.margin d)
    (hm : MeasurableSet S) (hs : S ⊆ Selection.selected C σ u)
    (hf : Selection.Family C σ u) : N.Digital := by
  intro R hR β hβ
  let F := Watch.restrict hf.fiber hs hm
  let E (J) := S ∩ Selection.record u ⁻¹' crisp R β J
  have he (J) : MeasurableSet (E J) := hm.inter (Selection.measurable_record u (crisp_meas ..))
  have hh (J) := (ae_restrict_iff' (he J)).mp
    (right_fibres (he J) (P := fun _ _ => True)
      (.of_forall fun _ => .of_forall fun _ => trivial))
  filter_upwards [ae_restrict_mem hm,F.pull (eventually_crisp hR hβ.1),
    ae_restrict_of_ae (ae_all_iff.mpr hh)] with l hl hx hy
  let x : S := ⟨l,hl⟩
  obtain ⟨J,hJ⟩ := hx.exists
  obtain ⟨_,D,hD,_,h₀,h₁⟩ := hy J ⟨hl,hJ⟩
  obtain ⟨T,hT,hx,ht⟩ := (N.model 0 x).selection.law.controls
  refine ⟨hl,D ∩ N.changes x,inter_subset_right,hD.inter (ha.full x).1,
    Streak.full_inter h₀ (ha.full x).2.2,?_⟩
  intro B η hη
  filter_upwards [faithful hR (u 0) C hd B hη hβ.2 hT J] with a hv ε hε
  have hg := hε.imp_right And.right
  refine ⟨hv _ ⟨hx,hJ⟩,hv _ ⟨ht _ hg,?_⟩⟩
  rcases hε with rfl|hε
  · rw [N.rate_zero]
    exact hJ
  rw [N.rate_mem hε.2]
  exact (h₁ ε hε.1).1.2

theorem AccurateDisplays.images {X Y : ℝ} (h : N.AccurateDisplays R B η β l ε a)
    (he : ε = 0 ∨ ε ∈ N.changes l) (hi : (N.model z l).Images η B ε a X Y)
    {Z : ℝ} (hz : Z ≤ exp (β*a)) (j : ℕ) (hj : j ≤ Grid.places R Z) :
    Grid.display R j X = Grid.display R j (gaussMap^[a] (Selection.record u l)) ∧
    Grid.display R j Y = Grid.display R j (gaussMap^[a] (Selection.record u (N.rate l ε))) :=
  ⟨h.1 _ (hi.values he).1 Z hz j hj,h.2 _ (hi.values he).2 Z hz j hj⟩

theorem Digital.images (h : N.Digital) (hR : 1 < R) (hb : β ∈ Ioo 0 Entropy.h) :
    ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, let x : S := ⟨l,hl⟩
      ∃ D ⊆ N.changes x, MeasurableSet D ∧ RightFull D ∧ ∀ B : ℝ, ∀ η > (0:ℝ),
        ∀ᶠ a in atTop, ∀ ε, ε = 0 ∨ ε ∈ D → ∀ z X Y, (N.model z x).Images η B ε a X Y →
          ∀ j ≤ Grid.places R (exp (β*a)),
            Grid.display R j X = Grid.display R j (gaussMap^[a] (Selection.record u l)) ∧
            Grid.display R j Y = Grid.display R j (gaussMap^[a] (Selection.record u (N.rate x ε))) := by
  filter_upwards [h R hR β hb] with l hl
  obtain ⟨hl,D,hD,hm,hf,hh⟩ := hl
  refine ⟨hl,D,hD,hm,hf,fun B η hη => ?_⟩
  filter_upwards [hh B η hη] with a ha ε he z X Y hv
  exact (ha ε he).images (he.imp_right (fun hd => hD hd)) hv le_rfl

/-- In particular, the whole calibrated experiment, at every round
and every launch, has the very same pair of ideal tapes. -/
def Canonical (N : Assembly δ d C σ u S) (R : ℕ) (l : S) (ε : ℝ) :=
  ε ∈ N.changes l ∧
    ∀ z (r : Rider (Data.first d)) (t : Rider (Data.second d))
      (f : Axes (N.west l r)) (g : Axes (N.series l t ε)) i j,
      let X := ((N.model z l).world ε).g
      ∀ a, ∀ Z ≤ 4*log (m ε),
        Tape.signal R a ε Z (f.signal X) i = Tape.target R a ε Z (Selection.record u l) ∧
        Tape.signal R a ε Z (g.signal X) j = Tape.target R a ε Z (Selection.record u (N.rate l ε))

theorem Digital.canonical (hd : N.Digital) (ha : N.Aligned v) (hR : 1 < R) :
    ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, ∃ D : Set ℝ, RightFull D ∧
      ∀ᶠ ε in 𝓝[>] 0, ε ∈ D → N.Canonical R ⟨l,hl⟩ ε := by
  have hs : 1 < h := by linarith only [Watch.Horizon.speed,log_three_gt_d9]
  filter_upwards [hd R hR 1 ⟨one_pos,hs⟩] with l hl
  obtain ⟨hl,D,hD,_,h₁,h₂⟩ := hl
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (h₂ 0 1 one_pos)
  have ht := (tendsto_log_atTop.comp m_top).const_mul_atTop (by norm_num : (0:ℝ) < 2)
  refine ⟨hl,D,h₁,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop (J:ℝ))] with ε he hε
  have hp := hD hε
  refine ⟨hp,?_⟩
  intro z r t f g i j _ a Z hz
  have hv := ha.pairing z ⟨l,hl⟩ r t
  obtain ⟨hx,hy⟩ := ha.signals hp z r t f g
  exact ⟨(tracked (hv.here_all ε f) i hx).ideal
    (fun a h => (hJ a h _ (.inr hε)).1) he hz,
    (tracked (hv.there_all ε (.inr hp) g) j hy).ideal
    (fun a h => (hJ a h _ (.inr hε)).2) he hz⟩

theorem budget_cap (c b : ℝ) : ∀ᶠ ε in 𝓝[>] 0, Cluster.budget c b ε ≤ 4*log (m ε) := by
  have hu := tendsto_log_atTop.comp m_top
  have hv := ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hu).const_mul c).add
    (hu.const_div_atTop b)
  rw [mul_zero,zero_add] at hv
  filter_upwards [hv.eventually_le_const zero_lt_two,
    m_top.eventually (eventually_gt_atTop 1)] with ε he hε
  simp only [Function.comp_apply,id_eq,← mul_div_assoc,← add_div,
    div_le_iff₀ (log_pos hε)] at he
  unfold Cluster.budget
  linarith only [he]

end
end Tidal.Letter.Assembly
