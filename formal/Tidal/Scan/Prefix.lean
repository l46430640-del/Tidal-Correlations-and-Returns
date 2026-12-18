import Tidal.Scan.Clock

open Set Filter Topology Real
namespace Tidal.Finite
noncomputable section
open Letter Letter.Scan
open scoped Classical

/-- All the information that the two real cuts use. -/
def Agrees (a b : ℂ) := a.re = b.re ∧ (a.im = 0 ↔ b.im = 0)

theorem Agrees.self (a : ℂ) : Agrees a a := ⟨rfl,Iff.rfl⟩

/-- Either mark can be selected afresh, also when counting the
passages from one mark to the next. -/
def Decoded (R : ℝ → ℂ) (x : ℝ) (N : ℕ) :=
  ∀ c, (∀ i ≤ N, word R c i = bits x i) ∧
    (∀ i < N, lengths R c i = Entropy.digit x i)

variable {E x : ℝ} {N : ℕ} {m : ℕ → ℝ} {τ : ℝ → ℝ} {F R : ℝ → ℂ}

/-- Reparametrize any finite record by its proper clock. Neither
an extension after the last marker nor conjugation affects the data. -/
theorem Prefix.decoded (h : Prefix x N E F m) (hz : τ 0 = 0)
    (hc : ContinuousOn τ (Icc 0 E)) (hs : StrictMonoOn τ (Icc 0 E))
    (hr : ∀ t ∈ Ico 0 E, Agrees (R (τ t)) (F t)) :
    Decoded R x N := by
  obtain ⟨s,a⟩ := h.advance
  let v (c : Cut) (i : ℕ) := match c with
    | .early => s i
    | .late => m i
  have hw (c : Cut) {i : ℕ} (hi : i ≤ N) : v c i ∈ Icc (s i) (m i) := by
    cases c
    · exact ⟨le_rfl,(a.early i hi).2.le⟩
    exact ⟨(a.early i hi).2.le,le_rfl⟩
  have ht (c : Cut) {i : ℕ} (hi : i ≤ N) : v c i ∈ Ico 0 E :=
    ⟨(a.early i hi).1.trans (hw c hi).1,(hw c hi).2.trans_lt (h.inside i hi).2⟩
  have hd (c : Cut) {i : ℕ} (hi : i ≤ N) := Ico_subset_Icc_self (ht c hi)
  have ho (c d : Cut) {i j : ℕ} (hij : i < j) (hj : j ≤ N) : v c i < v d j := by
    have h₁ := Nat.sub_add_cancel (by omega : 1 ≤ j)
    have h₂ := a.gap (j-1) (by omega)
    rw [h₁] at h₂
    exact (hw c (hij.le.trans hj)).2.trans_lt ((h.order.monotoneOn (hij.le.trans hj)
      (by show j-1 ≤ N; omega) (by omega)).trans_lt (h₂.trans_le (hw d hj).1))
  have markAt (c : Cut) (t) (ht : t ∈ Ico 0 E) :
      mark R c (τ t) ↔ ∃ i ≤ N, t = v c i := by
    unfold mark
    rw [(hr _ ht).1,(hr _ ht).2]
    cases c
    · exact a.exact t (Ico_subset_Icc_self ht)
    exact h.exact t (Ico_subset_Icc_self ht)
  have date (c : Cut) (i : ℕ) (hi : i ≤ N) : time R c i = τ (v c i) := by
    have huv (k : ℕ) (hk : k ≤ i) : 0 ≤ τ (v c k) :=
      hz.ge.trans (hs.monotoneOn (left_mem_Icc.mpr (le_trans (hd c hi).1 (hd c hi).2))
        (hd c (hk.trans hi)) (hd c (hk.trans hi)).1)
    refine (countAt (s := τ ∘ v c) (P := mark R c) ?_ huv ?_).csInf_eq
    · intro j hj k hk hjk
      exact hs (hd c (le_trans hj hi)) (hd c (le_trans hk hi)) (ho c c hjk (le_trans hk hi))
    intro u hu
    obtain ⟨t,hh,rfl⟩ := intermediate_value_Icc (hd c hi).1
      (hc.mono (Icc_subset_Icc_right (hd c hi).2)) ⟨hz.le.trans hu.1,hu.2⟩
    have h₁ : t ∈ Ico 0 E := ⟨hh.1,hh.2.trans_lt (ht c hi).2⟩
    rw [markAt c t h₁]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact ⟨k,le_of_not_gt (fun e => (ho c c e hk).not_ge hh.2),rfl⟩
    rintro ⟨k,hk,he⟩
    exact ⟨k,hk.trans hi,hs.injOn (Ico_subset_Icc_self h₁) (hd c (hk.trans hi)) he⟩
  intro c
  constructor
  · intro i hi
    rw [word,date _ _ hi]
    apply Bool.eq_iff_iff.mpr
    have he := (hr _ (ht (c i) hi)).1
    cases hc' : c i <;> rw [hc'] at he <;> rw [high,decide_eq_true_iff,he]
    · exact a.test i hi
    exact h.test i hi
  intro i hi
  let r := v (c i) i
  let t := v (c (i+1)) (i+1)
  let A := {u | u ∈ Ioo (m i) (m (i+1)) ∧ lower (F u)}
  have hi₀ : r ∈ Icc 0 E := hd _ hi.le
  have hj₀ : t ∈ Icc 0 E := hd _ hi
  have hi₁ : r ∈ Icc (s i) (m i) := hw _ hi.le
  have hj₁ : t ∈ Icc (s (i+1)) (m (i+1)) := hw _ hi
  have he : r < t := ho _ _ (Nat.lt_succ_self _) hi
  have ha : Icc r t ⊆ Icc 0 E := Icc_subset_Icc hi₀.1 hj₀.2
  have hb (u) (hu : u ∈ Icc r t) :
      ((R (τ u)).im = 0 ∧ (R (τ u)).re < 0) ↔ lower (F u) := by
    have hu' : u ∈ Ico 0 E := ⟨(ha hu).1,hu.2.trans_lt (hj₁.2.trans_lt (h.inside _ hi).2)⟩
    rw [(hr u hu').1,(hr u hu').2,lower]
  have hx : A ⊆ Ioc r t := by
    rintro u ⟨hu,hp⟩
    exact ⟨hi₁.2.trans_lt hu.1,le_of_not_gt fun h' =>
      a.clear _ hi u ⟨hj₁.1.trans_lt h',hu.2.le⟩ hp⟩
  have pass : passages R (τ r) (τ t) = τ '' A := by
    ext u
    constructor
    · rintro ⟨⟨hl,hu⟩,hm⟩
      obtain ⟨z,hz,rfl⟩ := intermediate_value_Icc he.le (hc.mono ha) ⟨hl.le,hu⟩
      have hp := (hb z hz).mp hm
      have hz' := (hs.lt_iff_lt hi₀ (ha hz)).mp hl
      refine ⟨z,⟨⟨lt_of_not_ge (fun h' => a.clear _ hi.le z ⟨hi₁.1.trans_lt hz',h'⟩ hp),?_⟩,hp⟩,rfl⟩
      exact lt_of_not_ge fun h' => a.clear _ hi z
        ⟨(a.early _ hi).2.trans_le h',hz.2.trans hj₁.2⟩ hp
    rintro ⟨z,hz,rfl⟩
    have hv := hx hz
    have hw := Ioc_subset_Icc_self hv
    exact ⟨⟨hs hi₀ (ha hw) hv.1,hs.monotoneOn (ha hw) hj₀ hv.2⟩,(hb z hw).mpr hz.2⟩
  have hin : InjOn τ A := hs.injOn.mono (hx.trans (Ioc_subset_Icc_self.trans ha))
  rw [Scan.lengths,date _ _ hi.le,date _ _ hi,pass,hin.ncard_image]
  exact h.lengths _ hi

end
end Tidal.Finite
