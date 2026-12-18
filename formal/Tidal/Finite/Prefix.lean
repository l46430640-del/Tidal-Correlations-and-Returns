import Tidal.Finite.Order
import Tidal.Finite.Perturb
import Tidal.Finite.Shelter

open Set Filter Topology Real
namespace Tidal.Finite
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse BianchiIX
open scoped Classical

/-! A finite observation ends after marker N (zero based).
The N intervening counts are part of the observation. -/

def upper (z : ℂ) := z.im = 0 ∧ 1 < z.re
def lower (z : ℂ) := z.im = 0 ∧ z.re < 0

structure Advance (x : ℝ) (N : ℕ) (E : ℝ) (F : ℝ → ℂ) (m s : ℕ → ℝ) : Prop where
  early : ∀ k ≤ N, s k ∈ Ico 0 (m k)
  gap : ∀ k < N, m k < s (k+1)
  clear : ∀ k ≤ N, ∀ t ∈ Ioc (s k) (m k), ¬lower (F t)
  exact : ∀ t ∈ Icc 0 E, (F t).im = 0 ∧ (F t).re < -4 ↔ ∃ k ≤ N, t = s k
  test : ∀ k ≤ N, (F (s k)).re < -27 ↔ Deviation.bit (gaussMap^[k] x) = true

structure Prefix (x : ℝ) (N : ℕ) (E : ℝ) (F : ℝ → ℂ) (m : ℕ → ℝ) : Prop where
  inside : ∀ k ≤ N, m k ∈ Ioo 0 E
  order : StrictMonoOn m (Iic N)
  exact : ∀ t ∈ Icc 0 E, upper (F t) ↔ ∃ k ≤ N, t = m k
  separated : ∀ t ∈ Icc 0 E, (F t).im = 0 →
    (F t).re ≠ 0 ∧ (F t).re ≠ 1 ∧ (F t).re ≠ 27/2
  transverse : ∀ t ∈ Ioo 0 E, lower (F t) ∨ upper (F t) →
    ∃ d ≠ 0, HasDerivAt (fun s => (F s).im) d t
  test : ∀ k ≤ N, 27/2 < (F (m k)).re ↔ Deviation.bit (gaussMap^[k] x) = true
  advance : ∃ s, Advance x N E F m s
  lengths : ∀ k < N, {t | t ∈ Ioo (m k) (m (k+1)) ∧ lower (F t)}.ncard = Entropy.digit x k

variable {a b : Train} {x C δ : ℝ} {j : ℕ → ℕ} {θ : ℝ → ℝ} {N : ℕ}

theorem announce (e : Timing.Chain b x j C) (h : Tube b a δ (j N)) (p : Piece a θ δ (j N))
    {F : ℝ → ℂ} (hf : ∀ t ∈ Icc 0 (crest a (j N)), F t = S (body a θ t))
    {m : ℕ → ℝ} (hm : ∀ k ≤ N, Ended a (j k) θ (m k)) :
    ∃ s, Advance x N (crest a (j N)) F m s := by
  have he (k : ℕ) (hk : k ≤ N) : ∃ t, Pass a (j k) θ t :=
    ((p.test _ (e.increasing.monotone hk)).passage_once (by have := first_two e k; omega)).exists
  choose! s hs using he
  have ho {i t} (hi : i ≤ j N) (ht : Pass a i θ t) : signals a i (body a θ t) :=
    ((h.tests i hi).2 t _ ht.1 ((p.test i hi).speed _ ht.1).1 ht.2.1).2.2.2 ht.2.2
  refine ⟨s,?_,?_,?_,?_,?_⟩
  · intro k hk
    have hi := e.increasing.monotone hk
    exact ⟨(p.block hi (hs k hk).1).1,(p.test _ hi).earlier (hs k hk) (hm k hk)⟩
  · intro k hk
    exact p.order (e.increasing.monotone hk.le) (e.increasing (Nat.lt_succ_self _))
      (hm k hk.le).1 (hs (k+1) hk).1 (.inr (hm k hk.le).2)
  · intro k hk t ht hneg
    have hi := e.increasing.monotone hk
    have hv : t ∈ arc a (j k) :=
      ⟨(hs k hk).1.1.trans ht.1.le,ht.2.trans (hm k hk).1.2⟩
    rw [hf _ (p.block hi hv)] at hneg
    exact ht.1.ne ((p.test _ hi).single (hs k hk) ⟨hv,hneg⟩)
  · intro t ht
    rw [hf _ ht]
    constructor
    · rintro ⟨hi,hl⟩
      obtain ⟨i,hj,ha⟩ := locate (a := a) (J := j N) (t := t) (by rwa [p.zero])
      have hp : Pass a i θ t := ⟨ha,hi,by linarith⟩
      obtain ⟨k,rfl⟩ := marked e ((h.stops i hj).mp ((ho hj hp).1.mp hl))
      have hk := e.increasing.le_iff_le.mp hj
      exact ⟨k,hk,(p.test _ hj).single hp (hs k hk)⟩
    rintro ⟨k,hk,rfl⟩
    have hi := e.increasing.monotone hk
    exact ⟨(hs k hk).2.1,(ho hi (hs k hk)).1.mpr ((h.stops _ hi).mpr (e.right k))⟩
  intro k hk
  have hi := e.increasing.monotone hk
  rw [hf _ (p.block hi (hs k hk).1),Deviation.bit,decide_eq_true_iff]
  exact (ho hi (hs k hk)).2.1.trans ((h.bits _ hi).trans (e.bits k))

theorem reproduce (e : Timing.Chain b x j C) (h : Tube b a δ (j N)) (p : Piece a θ δ (j N))
    {F : ℝ → ℂ} (hf : ∀ t ∈ Icc 0 (crest a (j N)), F t = S (body a θ t)) :
    ∃ m, Prefix x N (crest a (j N)) F m := by
  have he (k : ℕ) (hk : k ≤ N) : ∃ t, Ended a (j k) θ t := by
    have hi := e.increasing.monotone hk
    have hn := first_two e k
    exact (((p.test _ hi).end_once (by omega)).mpr ((h.stops _ hi).mpr (e.right k))).exists
  choose! m hm using he
  have on (k : ℕ) (hk : k ≤ N) := p.block (e.increasing.monotone hk) (hm k hk).1
  have loc (t : ℝ) (ht : t ∈ Icc 0 (crest a (j N))) :
      ∃ i ≤ j N, t ∈ arc a i := locate (by rwa [p.zero])
  refine ⟨m,?_,?_,?_,?_,?_,?_,announce e h p hf hm,?_⟩
  · intro k hk
    have hi := e.increasing.monotone hk
    have hh := hm k hk
    obtain ⟨s,hs⟩ := ((p.test _ hi).passage_once (by have := first_two e k; omega)).exists
    exact ⟨((p.block hi hs.1).1.trans_lt ((p.test _ hi).earlier hs hh)),
      ((p.test _ hi).interior hh.1 (.inr hh.2)).trans_le (before_cap hi (cap a _))⟩
  · intro k hk l hl hkl
    exact p.order (e.increasing.monotone hk) (e.increasing hkl)
      (hm k hk).1 (hm l hl).1 (.inr (hm k hk).2)
  · intro t ht
    rw [hf t ht]
    constructor
    · intro hh
      obtain ⟨i,hi,ha⟩ := loc t ht
      obtain ⟨_,_,_,_,hr,_⟩ := (p.test i hi).at_end ha hh
      obtain ⟨k,rfl⟩ := marked e ((h.stops _ hi).mp hr)
      have hk := e.increasing.le_iff_le.mp hi
      exact ⟨k,hk,(p.test _ hi).single_end ⟨ha,hh⟩ (hm k hk)⟩
    rintro ⟨k,hk,rfl⟩
    exact (hm k hk).2
  · intro t ht
    rw [hf t ht]
    obtain ⟨i,hi,ha⟩ := loc t ht
    intro hs
    obtain ⟨h₁,h₂,h₃,_⟩ := (h.tests _ hi).2 t _ ha ((p.test _ hi).speed _ ha).1 hs
    exact ⟨h₁,h₂,h₃⟩
  · intro t ht he
    obtain ⟨i,hi,ha⟩ := loc t (Ioo_subset_Icc_self ht)
    rw [hf t (Ioo_subset_Icc_self ht)] at he
    obtain ⟨d,hd,he⟩ := (p.test _ hi).transverse ha he
    refine ⟨d,hd,he.congr_of_eventuallyEq ?_⟩
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact congrArg Complex.im (hf u (Ioo_subset_Icc_self hu))
  · intro k hk
    have hi := e.increasing.monotone hk
    obtain ⟨_,_,_,_,_,_,hr⟩ := (p.test _ hi).at_end (hm k hk).1 (hm k hk).2
    rw [hf _ (on k hk),Deviation.bit,decide_eq_true_iff]
    exact hr.trans ((h.bits _ hi).trans (e.bits k))
  intro k hk
  have h₀ := e.increasing.monotone hk.le
  have h₁ := e.increasing.monotone (show k+1 ≤ N from hk)
  have hl := (p.count h₀ h₁ (hm k hk.le) (hm (k+1) hk)).trans (e.lengths k)
  refine Eq.trans (congrArg Set.ncard ?_) hl
  ext t
  simp only [mem_ofPred_eq]
  refine and_congr_right fun ht => ?_
  rw [hf t ⟨(on k hk.le).1.trans ht.1.le,ht.2.le.trans (on (k+1) hk).2⟩]
  rfl

end
end Tidal.Finite
