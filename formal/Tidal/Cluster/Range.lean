import Tidal.Cluster.Option
import Tidal.Cluster.Window

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

variable {q R s w H a k : ℕ} {d δ x b u σ V ε : ℝ} {E C : Set ℝ} {z : ℕ → Bool}
  {l : Fin (q+1) → ℝ} {D : Fin (q+1) → Set ℝ} {f : ℝ → ℝ}

theorem mesh_anti (x : ℝ) : Antitone (mesh x) :=
  fun _ _ hi => one_div_le_one_div_of_le (sq_pos_of_pos (Q_pos ..))
    (pow_le_pow_left₀ (Q_pos ..).le (Q_mono x hi) _)

/-- One base per possible date. The tape ends w rounds before the
known length split. At the split even base estimates may coincide. -/
structure Range (R s w : ℕ) (u b ε x : ℝ) (l : Fin (q+1) → ℝ)
    (f : ℝ → ℝ) (a : ℕ) : Prop where
  late : exp 1 ≤ m ε
  ready : 2*log (m ε) ≤ a
  narrow : w = 0 → ∀ i j, |l i-l j| ≤ ε*exp (-budget u b ε)
  options : ∀ j, Option R (budget u b ε) ε x (f (l 0+ε))
    (f (l j)) (f (l j+ε)) a (a+w) (a+w+(s+1)+j.val)

theorem range (hR : 1 < R) (hf : Scale.Calibrated V σ E f)
    (hb : ∀ t ∈ E, Base (f t)) (hl : ∀ j, Scale.Supply V σ (l j) E (D j) f)
    (hx : Base x) (ha : ∀ j, Agree (a+w+(s+1)) x (f (l j)) ∧
      Delay (f (l j)) (a+w+(s+1)) j.val)
    (h : Hit (stencil w z) (grid R k H) (target k H) a a (a+w+(s+1)) x)
    (hr : Ready δ x (grid R k H) (target k H) a)
    (hs : Lane z s q d δ C) (hσ : Streak.side σ (a+w) = 1)
    (hw : ∀ ε ∈ Icc (mesh x (a+w)/1000000000) (mesh x (a+w)),
      exp 1 ≤ m ε ∧ 2*log (m ε) ≤ a ∧ budget u b ε ≤ top k H)
    (he : ε ∈ partners (grid R k H) (target k H) C (l 0) a (a+w) f D) :
    ε ∈ Icc (mesh x (a+w)/2048) (mesh x (a+w)) ∧ (∀ j, ε ∈ D j) ∧
    Range R s w u b ε x l f a := by
  have h₀ := (ha 0).1
  have hn : a+w < a+w+(s+1) := by omega
  have hd := (h.toBlock.copy hx.typical.1 (hl 0).point h₀).split hn
  have ht := hs.amplitude hσ (hl 0) hd he
  rw [← same_mesh (h₀.mono hn.le)] at ht
  have hsmall : mesh x (a+w)/1000000000 ≤ ε := by linarith only [ht.1,positive x (a+w)]
  have hδ : δ*mesh x (a+w) ≤ ε := by
    linarith only [ht.1,mul_le_mul_of_nonneg_right hr.small (positive x (a+w)).le,positive x (a+w)]
  obtain ⟨hp,hu,hz⟩ := hw _ ⟨hsmall,ht.2⟩
  have hD := he.2.1
  have hv (j) := (hl j).allowed ε (hD j)
  have hm (i j) := h.motion hr.pos hx.typical.1 hf (hl i).base (hv i)
    (hl j).base (hv j) (ha i).1 (ha j).1
  refine ⟨ht,hD,hp,hu,fun hw i j => (hm i j).1.trans
    (hr.resolution hR hz (by simpa [hw] using hδ)),?_⟩
  intro j
  obtain ⟨⟨hy,hi,hv'⟩,hh⟩ := he.2.2
  have hr' : radius x a (target k H) = radius (f (l 0)) a (target k H) := by
    rw [radius,radius,same_mesh (h₀.mono h.le)]
  exact h.option hr hR hz ⟨lt_of_lt_of_le (div_pos (positive ..) (by norm_num)) ht.1,
    ht.2.trans (mesh_anti _ (Nat.le_add_right ..))⟩ hx (hb _ (hv 0)) (hb _ (hl j).base) (hb _ (hv j))
    (ha j).1 (ha j).2 (by omega) hs ⟨hy,agree (h₀.mono hn.le) hi,hv'⟩ (hr'.symm ▸ hh) (hm 0 j).2

end
end Tidal.Cluster
