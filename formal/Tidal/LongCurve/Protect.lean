import Tidal.LongCurve.Develop

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LongCurve
noncomputable section
open scoped NNReal

open Real Turn Flux LongWave Ribbon
open scoped ENNReal
variable {C M B L δ η T t s u R a b ε r : ℝ} {x : State} {v z U D : Datum} {K : Set Datum}
  {k m : ℕ} {o : Orbit}
open Homogeneous Quadrature Insertion Reduced Landing
open scoped ContDiff ENat
variable {P A E F d θ κ ν x₀ α β : ℝ} {g G W : World} {Y : ℝ → World}
variable {H : ℝ} {X : World}

theorem angle (hm : 2 ≤ m) (E P : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0, ε+frequency m E ε*P < π := by
  have he : Continuous (fun ε => ε+frequency m E ε*P) := by unfold frequency; fun_prop
  have ht : 0+frequency m E 0*P < π := by
    simpa [frequency,zero_pow (by omega : m ≠ 0)] using pi_pos
  exact (he.continuousAt.eventually (gt_mem_nhds ht)).filter_mono nhdsWithin_le_nhds

namespace Family
variable (q : Family P E d m g v Y)
include q

theorem safe (hg : Branch P g) (hd : 0 < d) (hp : 4*d < P)
    (he : 0 < ε) (ht : ε+frequency m E ε*P < π)
    (hβ : Roots g α β) (h₁ : β⁻¹*exp (-E) ≤ d/64) (h₂ : 2*exp (-E)/b ≤ d/64)
    (h : Select a b C m (base g E) v ε) :
    ∃ X, Source P X ∧ From E X (Y ε) (large P d) ∧ From E g (Y ε) (quiet d) := by
  obtain ⟨o,H,ho,hy,hi⟩ := h
  let κ := offset o E
  let ν := exp κ
  let F := Insertion.scale g E (input m g E v ε)
  let c := Insertion.shift g o ν ε F
  let L := 2*π/ν
  have hv : 0 < ν := exp_pos _
  have hl : exp κ*L = 2*π := mul_div_cancel₀ _ hv.ne'
  obtain ⟨hw,hs⟩ := scale_eq ho.zero hy he E
  have hw' : ν = frequency m E ε := hw
  rw [← hw'] at ht
  obtain ⟨W,hW⟩ := Reduced.radial hl o c ε
  obtain ⟨R,hR,h₀⟩ := budget hi ho hW
  rw [hs] at h₀
  have h₃ : o.s 0 = 0 := congrFun hy 1
  have hG := q.installed hg hd hW hs ho.zero h₃ (coat he hy ho.zero) rfl
  refine ⟨act F W,⟨o,κ,c,ε,L,F,H,W,ho,hW,?_,?_,rfl⟩,?_,outer hg hβ hG hd hp h₁⟩
  · unfold L
    rw [lt_div_iff₀ hv]
    linarith [pi_pos]
  · intro x hx
    exact (sin_pos_of_pos_of_lt_pi (add_pos he (mul_pos hv hx.1))
      (lt_trans (add_lt_add_right (mul_lt_mul_of_pos_left hx.2 hv) _) ht)).ne'
  intro T hT x hx
  refine shield hR (law hW.toSolution F) hG.toSolution (fun s hu y =>
    (hW.speed_eq (hs.trans_le hu.1) y).le) (fun y hy => ?_) hT
  obtain ⟨hl',hu⟩ := abs_le.mp (hy.trans (h₀.trans h₂))
  exact hG.inner y ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem protects (hg : Branch P g) (hd : 0 < d) (hp : 4*d < P)
    (hm : 2 ≤ m) (hA : A ≤ E) (hβ : Roots g α β)
    (h₁ : β⁻¹*exp (-E) ≤ d/64) (h₂ : 2*exp (-E)/b ≤ d/64)
    (h : Plenty k (Select a b C m (base g E) v)) :
    Plenty k (fun ε => ∃ X, Split P A d g X (Y ε)) := by
  apply h.mono
  filter_upwards [angle hm E P,self_mem_nhdsWithin] with ε ht he hε
  obtain ⟨X,hX,hs⟩ := q.safe hg hd hp he ht hβ h₁ h₂ hε
  exact ⟨X,hd,hp,hX,q.solutions ε,E,hA,hs⟩

end Family

end
end Tidal.LongCurve
