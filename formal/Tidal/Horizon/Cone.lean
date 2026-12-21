import Tidal.Horizon.Maximum
import Tidal.Return.Flow

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Horizon
noncomputable section
open scoped NNReal

open Real Weaver
open scoped ContDiff ENat
variable {ι : Type} [Fintype ι] {A B a b t s x y w z v P L : ℝ} {p : Point}
  {K : Set Point} {D : Point → ι → ℝ} {r c τ σ l : ℝ → ℝ}

def cone (A B x : ℝ) (r : ℝ → ℝ) :=
  {p : Point | p.1 ∈ Icc A B ∧ |p.2-x| ≤ r p.1}

structure Shrinks (A B : ℝ) (r c : ℝ → ℝ) : Prop where
  slope : ∀ s ∈ Icc A B, HasDerivAt r (-c s) s
  speed : ∀ s ∈ Icc A B, 0 < c s

namespace Shrinks
variable (h : Shrinks A B r c)
include h

theorem anti : AntitoneOn r (Icc A B) := by
  intro s hs t ht he
  exact Turn.decreases he fun u hu => by
    have h₁ := Icc_subset_Icc hs.1 ht.2 hu
    exact ⟨_,h.slope u h₁,neg_nonpos.mpr (h.speed u h₁).le⟩

theorem compact (x : ℝ) : IsCompact (cone A B x r) := by
  have hc : ContinuousOn r (Icc A B) :=
    fun _ hs => (h.slope _ hs).continuousAt.continuousWithinAt
  have he : IsClosed (cone A B x r) :=
    (isClosed_Icc.preimage continuous_fst).isClosed_le
      (continuous_snd.sub continuous_const).abs.continuousOn
      (hc.comp continuous_fst.continuousOn fun _ hp => hp)
  apply ((isCompact_Icc (a := A) (b := B)).prod
    (isCompact_Icc (a := x-r A) (b := x+r A))).of_isClosed_subset he
  intro p hp
  have ha := h.anti (left_mem_Icc.mpr (hp.1.1.trans hp.1.2)) hp.1 hp.1.1
  obtain ⟨hl,hr⟩ := abs_le.mp (hp.2.trans ha)
  exact ⟨hp.1,by constructor <;> linarith only [hl,hr]⟩

theorem inward (hp : p ∈ cone A B x r) (ht : A < p.1) (hv : |v| ≤ c p.1) :
    ∃ z : ℝ → ℝ, z p.1 = p.2 ∧ (∀ᶠ s in 𝓝[<] p.1, (s,z s) ∈ cone A B x r) ∧
      HasDerivAt z v p.1 := by
  have hc := h.speed p.1 hp.1
  refine ⟨fun s => p.2+v/c p.1*(r p.1-r s),by simp,?_,?_⟩
  · filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    have he : s ∈ Icc A B := ⟨hs.1.le,hs.2.le.trans hp.1.2⟩
    have hr := h.anti he hp.1 hs.2.le
    refine ⟨he,?_⟩
    dsimp only
    rw [add_sub_right_comm]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_div,abs_of_pos hc,abs_of_nonpos (sub_nonpos.mpr hr)]
    apply (add_le_add hp.2 (mul_le_of_le_one_left (by linarith only [hr])
      ((div_le_one hc).mpr hv))).trans_eq
    ring
  · apply ((((h.slope _ hp.1).const_sub (r p.1)).const_mul (v/c p.1)).const_add
      p.2).congr_deriv
    field_simp

end Shrinks

end
end Tidal.Horizon
