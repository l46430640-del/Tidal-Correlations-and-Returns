import Tidal.Cluster.Many
import Tidal.Spelling.Peak

open Set Filter Topology Real MeasureTheory
namespace Tidal.Cluster
noncomputable section
open scoped ENNReal

def loss (s q : ℕ) := portion (Spelling.peak s) q / (q+1:ℝ)

theorem loss_pos (s q : ℕ) : 0 < loss s q :=
  div_pos (portion_pos (Spelling.peak_pos _) _) (by positivity)

/-- A lower bound on joint ambiguity at some tuple of bases becomes a
lower bound at almost every *fixed* base. Only outer lengths are used. -/
theorem frequent_loss {S : Set ℝ} (hm : MeasurableSet S) (u : ℝ) (q : ℕ)
    (F : ℝ → Set ℝ)
    (h : ∀ E ⊆ S, 0 < volume E → ∀ v > 0, ∃ U ∈ Ioo (0:ℝ) v, ∃ J : Set ℝ,
      ENNReal.ofReal ((q+1:ℝ)*(u*U)) ≤ volume J ∧ ∃ l : Fin (q+1) → ℝ,
        (∀ j, l j ∈ E) ∧ ∀ ε ∈ J, ε ∈ Ioc (0:ℝ) U ∧ ∃ j, ε ∈ F (l j)) :
    ∀ᵐ l ∂volume.restrict S, ∃ᶠ r in 𝓝[>] (0:ℝ),
      ENNReal.ofReal (u*r) ≤ volume (Ioo 0 r ∩ F l) := by
  let P (l r : ℝ) := ENNReal.ofReal (u*r) ≤ volume (Ioo 0 r ∩ F l)
  let E := {l | ¬(l ∈ S → ∃ᶠ r in 𝓝[>] (0:ℝ), P l r)}
  rw [ae_restrict_iff' hm,ae_iff]
  change volume E = 0
  by_contra hh
  have he : E ⊆ S := fun l hl => by_contra fun hn => hl (fun h => (hn h).elim)
  have hu (l) (hl : l ∈ E) : ∀ᶠ r in 𝓝[>] (0:ℝ), ¬P l r :=
    not_not.mp (fun ha => hl fun _ => ha)
  obtain ⟨H,hH,hp,t,ht,hr⟩ := Rival.freeze (pos_iff_ne_zero.mpr hh) hu
  obtain ⟨U,hU,J,hJ,l,hl,hj⟩ := h H (hH.trans he) hp t ht
  let A j := Ioo 0 U ∩ F (l j)
  have hs : J \ {U} ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin (q+1))), A j := by
    rintro ε ⟨hε,hd⟩
    obtain ⟨he,j,hf⟩ := hj ε hε
    exact mem_biUnion (Finset.mem_univ j) (show ε ∈ A j from
      ⟨⟨he.1,lt_of_le_of_ne he.2 hd⟩,hf⟩)
  have hb (j) : volume (A j) < ENNReal.ofReal (u*U) :=
    lt_of_not_ge (hr (l j) (hl j) U hU)
  have hi := (measure_mono (μ := volume) hs).trans (measure_biUnion_finset_le ..)
  rw [measure_sdiff_null (measure_singleton U)] at hi
  have hh' := (hJ.trans hi).trans_lt
    (ENNReal.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hb j))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),Nat.cast_add,Nat.cast_one] at hh'
  exact lt_irrefl _ hh'

end
end Tidal.Cluster
