import Tidal.Near.Shape

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Pulse Shadow Tides Residue

namespace Probe
variable {δ M : ℝ}

theorem accuracy (C : ℝ) (hd : 0 < δ) (hb : 0 ≤ M) (σ : Side) :
    ∃ A, ∀ w : Probe C δ M, A ≤ w.prior →
      quad (Tides.data (w.point σ)) ≠ 0 ∧ |(S (w.point σ)).re - σ.prediction w.a w.j| ≤ 1/1000 := by
  obtain ⟨b,hb',A,hA⟩ := shape C hd hb σ
  have ht : Tendsto (fun t => b*log t^2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_log_atTop).const_mul_atTop hb'
  obtain ⟨L,hL⟩ := (tendsto_exp_neg_atTop_nhds_zero.comp ht).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ)<1/1000)) |>.exists_forall_of_atTop
  refine ⟨max A L,fun w h => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  obtain ⟨hr,he⟩ := hA w h₁
  refine ⟨hr,?_⟩
  have hv := (Complex.abs_re_le_norm _).trans (he.trans (hL w.prior h₂))
  rw [Complex.sub_re,Complex.ofReal_re] at hv
  exact hv

end Probe

open Side

def TidalBand (a : Train) (j : ℕ) (δ M : ℝ) : Prop :=
  ∀ θ₁ θ₂ u₁ u₂ r₁ r₂, δ ≤ |sin θ₁| → δ ≤ |sin θ₂| →
    u₁ ∈ band M → u₂ ∈ band M → r₁ ∈ band M → r₂ ∈ band M →
    let x := incoming.pointAt a j θ₁ u₁ r₁
    let y := outgoing.pointAt a j θ₂ u₂ r₂
    quad (Tides.data x) ≠ 0 ∧ quad (Tides.data y) ≠ 0 ∧
      (S x).re ∈ Ioo (44/100:ℝ) (56/100) ∧ (S y).re ∈ Ioo (70/100:ℝ) (89/100)

theorem bands {δ M : ℝ} (C : ℝ) (hd : 0 < δ) (hb : 0 ≤ M) :
    ∃ A, ∀ a : Train, Controlled a C → ∀ j, 0 < j → A ≤ a.T (j-1) →
      Shadow.q a.r j ∈ Icc (5/2:ℝ) 3 → TidalBand a j δ M := by
  obtain ⟨L,hL⟩ := Probe.accuracy C hd hb incoming
  obtain ⟨R,hR⟩ := Probe.accuracy C hd hb outgoing
  refine ⟨max L R,?_⟩
  intro a ha j hj hh hq θ₁ θ₂ u₁ u₂ r₁ r₂ h₁ h₂ hu₁ hu₂ hr₁ hr₂
  obtain ⟨e₁,e₂⟩ := max_le_iff.mp hh
  obtain ⟨h₁',hs⟩ := hL ⟨a,j,ha,hj,θ₁,h₁,u₁,r₁,hu₁,hr₁⟩ e₁
  obtain ⟨h₂',ht⟩ := hR ⟨a,j,ha,hj,θ₂,h₂,u₂,r₂,hu₂,hr₂⟩ e₂
  exact ⟨h₁',h₂',Ranks.bands hq hs ht⟩

theorem TidalBand.measured {a : Train} {j : ℕ} {δ M : ℝ} (h : TidalBand a j δ M)
    (hb : 0 ≤ M) (θ : ℝ → ℝ)
    (hl : δ ≤ |sin (θ (incoming.center a j))|) (hr : δ ≤ |sin (θ (outgoing.center a j))|) :
    (S (body a θ (incoming.center a j))).re ∈ Ioo (44/100:ℝ) (56/100) ∧
      (S (body a θ (outgoing.center a j))).re ∈ Ioo (70/100:ℝ) (89/100) := by
  have hz : (0:ℝ) ∈ band M := by simpa [band] using hb
  have he := (h _ _ _ _ _ _ hl hr hz hz hz hz).2.2
  simpa only [pointAt,eventAt,Chart.clock_zero,Chart.angle_zero] using! he

end
end Tidal.Zoom
