import Tidal.Echo.Insertion

open Set Filter Topology Real
namespace Tidal.Echo
noncomputable section
open BianchiIX MeasureTheory Entropy
open Deviation (bit median)
open scoped Classical ENNReal

open Mixing (J)
open Letter (bits)
variable {E : Set ℝ} {x z : ℝ} {r : ℕ} {p q : List ℕ}

def Design (p q : List ℕ) (r : ℕ) :=
  Legal p ∧ Legal q ∧ ∀ z ∈ J, Good (gaussWord p z) ∧ Good (gaussWord q z) ∧
    Pulse 0 r (gaussWord p z) (gaussWord q z)

theorem corner (hz : Good z) (hw : bit z = true)
    {d : ℕ} (hd : d = 2 ∨ d = 3) (hr : r = 0 ∧ d = 3 ∨ r = 1 ∧ d = 2) :
    Good (add d z) ∧ Good (add (d+1) z) ∧ Pulse 0 r (add d z) (add (d+1) z) := by
  have hu : 1 ≤ d := by omega
  obtain ⟨_,h1,h2⟩ := step hu hz.1
  obtain ⟨_,h3,h4⟩ := step (Nat.le_succ_of_le hu) hz.1
  obtain ⟨ha,hb⟩ := side hu hz
  obtain ⟨hc,he⟩ := side (Nat.le_succ_of_le hu) hz
  have ht : 0+(r-1) = 0 := by omega
  refine ⟨ha,hc,Or.inl ?_,?_,?_⟩
  · rw [ht,h1,h3]
  · rintro (_|i) hi
    · omega
    rw [next_digit,next_digit,h2,h4]
  rintro (_|i)
  · rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [bits,hb,he,hw,letter]
  rw [next_bit,next_bit,h2,h4]
  simp only [ne_eq,not_true_eq_false,false_iff]
  omega

theorem designs (r : ℕ) : ∃ p q, Design p q r := by
  cases r with
  | zero =>
    refine ⟨[3,3],[4,3],by simp [Legal],by simp [Legal],fun z hz => ?_⟩
    exact corner (three hz).1 (three hz).2 (d := 3) (by simp) (by simp)
  | succ r =>
    induction r with
    | zero =>
      refine ⟨[2,3],[3,3],by simp [Legal],by simp [Legal],fun z hz => ?_⟩
      exact corner (three hz).1 (three hz).2 (d := 2) (by simp) (by simp)
    | succ r ih =>
      obtain ⟨p,q,hp,hq,h⟩ := ih
      have ok (s : List ℕ) (hs : Legal s) : Legal (2::s) :=
        fun i hi => (List.mem_cons.mp hi).elim (by intro e; rw [e]; decide) (hs i)
      refine ⟨2::p,2::q,ok p hp,ok q hq,fun z hz => ?_⟩
      obtain ⟨hx,hy,ht⟩ := h z hz
      have hh : bit (gaussWord p z) ≠ bit (gaussWord q z) := (ht.2.2 0).mpr (by omega)
      have hd : 1 ≤ 2 := by decide
      obtain ⟨ha,hb⟩ := side hd hx
      obtain ⟨hc,he⟩ := side hd hy
      exact ⟨ha,hc,prepend hd hx.1 hy.1 ht (by omega)
        (by simp [hb,he,letter,hh]) (by intro; omega)⟩

theorem Design.stopped (h : Design p q r) (w : List ℕ) (hw : Legal w) (z : ℝ) (hz : z ∈ J) :
    Pulse (1+w.length) r (graft w (3::p) z) (graft w (3::q) z) := by
  obtain ⟨hx,hy,hh⟩ := h.2.2 z hz
  have he := (three hx.1).2.trans (three hy.1).2.symm
  exact (extend hw (three hx.1).1 (three hy.1).1 (guard (by norm_num) hx hy hh he) he).2.2.2

theorem isolated {u : ℝ → ℝ} (hx : Flexible E u x) (N r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε ∈ Ioo 0 δ, x+ε ∈ E ∧ ∃ a > N, Pulse a r (u x) (u (x+ε)) := by
  obtain ⟨p,q,h⟩ := designs r
  have ok (s : List ℕ) (hs : Legal s) : Legal (3::s) :=
    fun i hi => (List.mem_cons.mp hi).elim (by intro e; rw [e]; decide) (hs i)
  have hd : Apart (3::p) (3::q) := fun z hz =>
    (h.stopped [] (by simp [Legal]) z hz).distinct
  obtain ⟨ε,he,hy,w,hw,hN,z,hz,ht⟩ := hx _ _ (ok p h.1) (ok q h.2.1) hd N δ hδ
  refine ⟨ε,he,hy,1+w.length,by omega,?_⟩
  rcases ht with ⟨hl,hr⟩|⟨hl,hr⟩ <;> rw [hl,hr]
  · exact h.stopped w hw z hz
  exact (h.stopped w hw z hz).symm

end
end Tidal.Echo
