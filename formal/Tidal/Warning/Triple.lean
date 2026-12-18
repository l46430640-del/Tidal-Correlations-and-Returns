import Tidal.Warning.Stage

open Set Filter Topology Real MeasureTheory
namespace Tidal.Warning
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Cluster
open Subsequence (letter)

variable {R s w H a k : ℕ} {d x b u σ V ε c : ℝ} {E : Set ℝ} {v : ℕ → Bool}
  {l : Fin 3 → ℝ} {D : Fin (2+1) → Set ℝ} {f : ℝ → ℝ} {e : Bool}

/-- Keep both opposite bits synchronized across all three bases.
Only the bit after the free zero can separate the last two dates. -/
theorem triple (hR : 1 < R) (hf : Scale.Calibrated V σ E f)
    (hb : ∀ t ∈ E, Base (f t)) (hl : ∀ j, Scale.Supply V σ (l j) E (D j) f)
    (hx : Base x) (ha : ∀ j, Agree (a+w+(s+1)) x (f (l j)) ∧
      Prefix (f (l j)) (a+w+(s+1)) j)
    (h : Hit (stencil w v) (grid R k H) (target k H) a a (a+w+(s+1)) x)
    (hr : Ready d x (grid R k H) (target k H) a) (hd : 0 < d)
    (hs : ∀ j, gaussMap^[a+w] (f (l j)) ≤ d)
    (hσ : Streak.side σ (a+w) = 1) (hc : 1 ≤ c) (hsim : Scale.Similar f (l 0) c d (D 0))
    (hw : ∀ ε ∈ Icc (d*mesh x (a+w)) (mesh x (a+w)),
      exp 1 ≤ m ε ∧ 2*log (m ε) ≤ a ∧ budget u b ε ≤ top k H)
    (he : ε ∈ partners (grid R k H) (target k H) (safe v s e d) (l 0) a (a+w) f D)
    (hgap : ∀ j, First (differs (f (l j)) (f (l j+ε))) (gap (f (l j)) (f (l j+ε)))) :
    ε ∈ Ioo 0 (span (f (l 0)) (a+w) c) ∧ 2*log (m ε) ≤ a ∧ (∀ j, ε ∈ D j) ∧
    ∃ g : Fin 3 → ℕ, Separated e g ∧
      ∀ j, Cluster.Option R (budget u b ε) ε x (f (l 0+ε)) (f (l j)) (f (l j+ε)) a (a+w) (g j) := by
  have hn : a+w < a+w+(s+1) := by omega
  have h₀ := (ha 0).1
  have heq := same_mesh (h₀.mono hn.le)
  have ht := step_size hd hσ (hl 0) hc hsim (hs 0) he
  have ht' := ht.2.trans_le (span_mem hc _).2
  rw [← heq] at ht'
  have hw' := hw ε ⟨by rw [heq]; exact ht.1.le,ht'.le⟩
  have hD := he.2.1
  have hv (j) := (hl j).allowed ε (hD j)
  have hm (j) := (h.motion hr.pos hx.typical.1 hf (hl 0).base (hv 0)
    (hl j).base (hv j) (ha 0).1 (ha j).1).2
  refine ⟨⟨he.1.1,ht.2⟩,hw'.2.1,hD,?_⟩
  obtain ⟨⟨hy,hi,hy'⟩,hh⟩ := he.2.2
  have hr' : radius x a (target k H) = radius (f (l 0)) a (target k H) := by
    rw [Cluster.radius,Cluster.radius,same_mesh (h₀.mono h.le)]
  let y := f (l 0+ε)
  have hfan : y ∈ fan x (a+w) (safe v s e d) := ⟨hy,agree (h₀.mono hn.le) hi,hy'⟩
  let z := gaussMap^[a+w] y
  have hlower : 2*65536*d < z := hy'.2.1
  have hupper : z < 1/3 := hy'.1.1.2
  let g (j) := gap (f (l j)) (f (l j+ε))
  have hopt (j) : Cluster.Option R (budget u b ε) ε x y (f (l j)) (f (l j+ε)) a (a+w) (g j) ∧
      Date (a+w+(s+1)) (g j) (letter z (s+1)) (letter z (s+2)) j := by
    have hj := hb _ (hl j).base
    have hj' := hb _ (hv j)
    obtain ⟨htj,hsj⟩ := near_tail hd (hr.width (h.scale hn)) hfan hj'.typical.1 (hm j)
      (show z ∈ Icc (65536*d) (1-65536*d) from ⟨by linarith,by linarith⟩)
    obtain ⟨ht,h₁,h₂⟩ := hy'.2.2 _ (hj'.typical.1.iter _) hsj
    have hmin : 2*d < gaussMap^[a+w] (f (l j+ε)) := by
      change |z-_| ≤ _ at hsj
      linarith only [hlower,hd,(abs_le.mp hsj).2]
    obtain ⟨h₃,h₄⟩ := dates hj hj' (agree ((ha j).1.mono hn.le).symm htj)
      (h.toBlock.copy hx.typical.1 hj.typical.1 (ha j).1) (hs j) ht hmin (ha j).2 (hgap j)
    rw [h₁,h₂] at h₄
    exact ⟨h.record hr hR hw'.2.2 ⟨he.1.1,ht'.le.trans (mesh_anti _ (Nat.le_add_right ..))⟩
      hx (hb _ (hv 0)) hj hj' (ha j).1 hfan.2.1 htj (zone_digit hy'.1) (zone_digit ht)
      (hr'.symm ▸ hh) (hm j) h₃ rfl,h₄⟩
  exact ⟨g,separate (fun j => (hopt j).2) hy'.1.2.2,fun j => (hopt j).1⟩

end
end Tidal.Warning
