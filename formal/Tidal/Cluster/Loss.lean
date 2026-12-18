import Tidal.Cluster.End
import Tidal.Cluster.Harmonic
import Tidal.Spelling.Tally

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Spelling (tally)

variable {u : ℕ → Bool} {T A x : ℝ} {n p k s H M : ℕ} {E : Set ℝ}

theorem Room.log_pos (r : Room A T H k) : 0 < log (H:ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < H by have := r.large; omega))

private def count (u : ℕ → Bool) (n p j : ℕ) := tally (fun i => u (p-n+i)) j

private theorem next (u : ℕ → Bool) {n p : ℕ} (h : n ≤ p) (j : ℕ) :
    count u n p (j+1) = (if u (p-n) then 1 else 0) + count u n (p+1) j := by
  rw [count,add_comm j,Spelling.tally_add]
  rw [count,show 1 = 0+1 by rfl,Spelling.tally_next]
  simp only [Nat.zero_add,Nat.add_zero,show ∀ i, p-n+(1+i) = p+1-n+i from fun i => by omega]
  simp [show ∀ f, tally f 0 = 0 by simp [tally]]

def largeAt (u : ℕ → Bool) (M n p : ℕ) (z : ℝ) :=
  ∀ i ∈ Ico n p, u (i-n) = true → M ≤ digit z i

private theorem mass (r : Room A T H k) (hE : ∀ z ∈ E, Point z)
    (hM : 400000000 ≤ M) (hr : (M+1)^2 ≤ H) (j : ℕ)
    (h : ∀ z ∈ E, Agree p x z → (∀ i ∈ Ico p (p+j), u (i-n) = true → M ≤ digit z i) →
      ¬ Hit u A T H n (p+j+1) z)
    (hx : Point x) (hs : Block u x n p) (hf : u (p+j-n) = true)
    (hb : Q x p*((H+1:ℝ)^count u n p j*2^j) ≤ cap H k*Q x n) :
    ENNReal.ofReal (log H^count u n p j/2^j/(16*T*Q x n*Q x p)) ≤
      volume (cyl x p \ cloud E (p+j+1)) := by
  have ht := r.size
  have hl := r.log_pos
  induction j generalizing p x with
  | zero =>
    simp only [count,tally,Finset.range_zero,Finset.sum_empty,pow_zero,mul_one,div_one,
      Nat.add_zero] at hb hf ⊢
    exact r.last hE (fun z hz ha => h z hz ha (by simp)) hx hs hf ((div_le_iff₀ (Q_pos ..)).mpr hb)
  | succ j ih =>
    have hq := Q_pos x n
    have hm : p+j.succ = p+1+j := by omega
    rw [next u hs.le,pow_add,pow_succ' (2:ℝ),mul_div_mul_comm,mul_div_assoc,
      ← div_div (log H ^ _ / _),hm]
    rw [hm] at h hf
    refine step x p _ hM hr (by positivity) (cloud_meas ..) ?_
    intro y hy ha hd hbig hd'
    rw [div_div,same_Q (ha.mono hs.le)]
    refine ih ?_ hy (hs.extend hx hy ha hd) hf ?_
    · intro z hz ha' hlarge
      refine h z hz (agree ha (ha'.mono p.le_succ)) ?_
      rintro i ⟨hi,hj⟩ hb'
      rcases hi.eq_or_lt with rfl|hi
      · exact (hbig hb').trans_eq (label hy (hE z hz) ha' (Nat.lt_succ_self _))
      exact hlarge i ⟨hi,hj⟩ hb'
    rw [← same_Q (ha.mono hs.le)]
    refine le_trans (mul_le_mul_of_nonneg_right hd' (by positivity)) ?_
    rw [next u hs.le,pow_add,pow_succ' (2:ℝ)] at hb
    exact le_trans (le_of_eq (by ring)) hb

def share (T : ℝ) (H s k : ℕ) := log H^s/2^k/(16*T)

/-- Fix the digit immediately before the rapid block as well. This
sets the distortion at the entrance without using up a free digit. -/
theorem Room.decrease (r : Room A T H (s+1)) (hE : ∀ z ∈ E, Point z)
    (hu : tally u k = s) (hf : u k = true) (hH : 2^k ≤ H)
    (hM : 400000000 ≤ M) (hr : (M+1)^2 ≤ H)
    (h : ∀ z ∈ E, M ≤ digit z n → largeAt u M (n+1) (n+1+k) z →
      ¬ Hit u A T H (n+1) (n+1+(k+1)) z) :
    share T H s k / (M+1:ℝ)^2 * volume.real E ≤
      volume.real (cloud E n)-volume.real (cloud E (n+1+(k+1))) := by
  have ht := r.size
  have hl := r.log_pos
  refine Cluster.decrease hE (by omega) (by unfold share; positivity) ?_
  intro y hy
  obtain ⟨x,hx,ha,hd⟩ := Watch.extension y n ⟨M,by omega⟩
  change digit x n = M at hd
  have h₀ : Block u x (n+1) (n+1) := ⟨le_rfl,fun i hi => False.elim (hi.2.not_ge hi.1)⟩
  rw [← Nat.add_assoc (n+1) k] at h ⊢
  have hc : count u (n+1) (n+1) k = s := by simpa [count] using hu
  have hq := Q_pos x (n+1)
  have hb : Q x (n+1)*((H+1:ℝ)^count u (n+1) (n+1) k*2^k) ≤ cap H (s+1)*Q x (n+1) := by
    rw [hc,cap,pow_succ,mul_comm (Q x _)]
    apply mul_le_mul_of_nonneg_right _ hq.le
    exact mul_le_mul_of_nonneg_left
      (le_trans (by exact_mod_cast hH : (2:ℝ)^k ≤ H) (by simp)) (by positivity)
  have hi := mass r hE hM hr k (n := n+1) (p := n+1)
    (fun z hz hz' => h z hz (hd.symm.trans (label hx (hE z hz) hz' n.lt_succ_self)).le)
    hx h₀ (by simpa using hf) hb
  rw [hc] at hi
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hi.trans
    (measure_mono (sdiff_subset_sdiff_left (contained ha))))
  have he := (advance hx n).2
  rw [hd,← same_Q ha] at he
  have hq' := Q_pos y n
  rw [mesh,share,mul_one_div,div_div,div_div,mul_assoc _ (Q x _) (Q x _),← sq]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [← mul_pow]
  gcongr

end
end Tidal.Cluster
