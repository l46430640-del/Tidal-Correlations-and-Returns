import Tidal.Cluster.Toggle
import Tidal.Cluster.Range

open Set Filter Topology Real MeasureTheory
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

variable {R s w H a k : ℕ} {δ x b u σ V ε : ℝ} {E C : Set ℝ} {z : ℕ → Bool}
  {l : Fin 2 → ℝ} {D : Fin (1+1) → Set ℝ} {f : ℝ → ℝ}

structure Double (R s w : ℕ) (u b ε x : ℝ) (l : Fin 2 → ℝ)
    (f : ℝ → ℝ) (a : ℕ) : Prop where
  late : exp 1 ≤ m ε
  ready : 2*log (m ε) ≤ a
  narrow : w = 0 → ∀ i j, |l i-l j| ≤ ε*exp (-budget u b ε)
  options : ∃ g : Fin 2 → ℕ, min (g 0) (g 1) = a+w+(s+1) ∧ g 0 ≠ g 1 ∧
    ∀ j, Option R (budget u b ε) ε x (f (l 0+ε)) (f (l j)) (f (l j+ε)) a (a+w) (g j)

theorem double (hR : 1 < R) (hf : Scale.Calibrated V σ E f) (hv : Scale.error V ≤ 1/100000)
    (hb : ∀ t ∈ E, Base (f t)) (hl : ∀ j, Scale.Supply V σ (l j) E (D j) f)
    (hx : Base x) (ha : ∀ j, Agree (a+w+(s+1)) x (f (l j)) ∧
      Delay (f (l j)) (a+w+(s+1)) j.val)
    (h : Hit (stencil w z) (grid R k H) (target k H) a a (a+w+(s+1)) x)
    (hr : Ready δ x (grid R k H) (target k H) a)
    (hs : Band z s δ C) (hσ : Streak.side σ (a+w) = 1)
    (hw : ∀ ε ∈ Icc (mesh x (a+w)/1000000000) (mesh x (a+w)),
      exp 1 ≤ m ε ∧ 2*log (m ε) ≤ a ∧ budget u b ε ≤ top k H)
    (he : ε ∈ partners (grid R k H) (target k H) C (l 0) a (a+w) f D)
    (hgap : ∀ j, First (differs (f (l j)) (f (l j+ε))) (gap (f (l j)) (f (l j+ε)))) :
    ε ∈ Icc (mesh x (a+w)/1000000000) (span (f (l 0)) (a+w)) ∧ (∀ j, ε ∈ D j) ∧
    Double R s w u b ε x l f a := by
  have h₀ := (ha 0).1
  have hn : a+w < a+w+(s+1) := by omega
  have hd := (h.toBlock.copy hx.typical.1 (hl 0).point h₀).tall hn
  have ht := hs.amplitude hσ (hl 0) hv hd he
  have hle := (span_bounds (hl 0).point (a+w)).2
  rw [← same_mesh (h₀.mono hn.le)] at ht hle
  have ht' : ε ≤ mesh x (a+w) := by linarith only [ht.2,hle,positive x (a+w)]
  obtain ⟨hp,hu,hz⟩ := hw _ ⟨ht.1,ht'⟩
  have hD := he.2.1
  have hv (j) := (hl j).allowed ε (hD j)
  have hm (i j) := h.motion hr.pos hx.typical.1 hf (hl i).base (hv i)
    (hl j).base (hv j) (ha i).1 (ha j).1
  have hδ : δ*mesh x (a+w) ≤ ε := by
    have hd' : δ ≤ 1/10^14 := hs.le.trans
      (div_le_div_of_nonneg_right (Spelling.ceiling ..) (by norm_num))
    linarith only [ht.1,mul_le_mul_of_nonneg_right hd' (positive x (a+w)).le,positive x (a+w)]
  refine ⟨ht,hD,hp,hu,fun hw i j => (hm i j).1.trans
    (hr.resolution hR hz (by simpa [hw] using hδ)),?_⟩
  obtain ⟨⟨hy,hi,hv'⟩,hh⟩ := he.2.2
  have hr' : radius x a (target k H) = radius (f (l 0)) a (target k H) := by
    rw [radius,radius,same_mesh (h₀.mono h.le)]
  let y := f (l 0+ε)
  have hy' : y ∈ fan x (a+w) C := ⟨hy,agree (h₀.mono hn.le) hi,hv'⟩
  obtain ⟨hy₃,r,hrx⟩ := hs.protected (hr.width (h.scale hn)) hy'
  let g (j : Fin 2) := gap (f (l j)) (f (l j+ε))
  let p := a+w+(s+1)
  have hopt (j) : Option R (budget u b ε) ε x y (f (l j)) (f (l j+ε)) a (a+w) (g j) ∧
      p ≤ g j ∧ (g j = p ↔ decide (j.val ≠ 0) ≠ r) := by
    have hj := hb _ (hl j).base
    have hj' := hb _ (hv j)
    obtain ⟨htj,hsj⟩ := hrx _ hj'.typical.1 (hm 0 j).2
    obtain ⟨h₁,h₂,h₃⟩ := toggle hj hj' (agree ((ha j).1.mono hn.le).symm htj)
      (h.toBlock.copy hx.typical.1 hj.typical.1 (ha j).1) hsj (hgap j)
    rw [(ha j).2.next_bit hj] at h₃
    exact ⟨h.record hr hR hz ⟨he.1.1,ht'.trans (mesh_anti _ (Nat.le_add_right ..))⟩
      hx (hb _ (hv 0)) hj hj' (ha j).1 hy'.2.1 htj hy₃ (shade_digit hsj).1
      (hr'.symm ▸ hh) (hm 0 j).2 h₁ rfl,h₂,h₃⟩
  obtain ⟨h₁,h₂⟩ := (hopt 0).2
  obtain ⟨h₃,h₄⟩ := (hopt 1).2
  refine ⟨g,?_,?_,fun j => (hopt j).1⟩
  · cases r <;> norm_num at h₂ h₄ <;> omega
  cases r <;> norm_num at h₂ h₄ <;> omega

end
end Tidal.Cluster
