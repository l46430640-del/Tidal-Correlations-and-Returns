import Tidal.Science.Logbook
import Tidal.Pulse.Readout

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Pulse Residue
open scoped Classical Matrix

namespace Sensor
open BianchiIX Entropy Timing

/-- Once the current reduced phase is resolved, the area time of the
following bit is still finite in the same residue field. -/
theorem adjacent {A C x : ℝ} (b : Logbook A C x) (i : ℕ) :
    b.a.T (b.j (i+1)) ≤ exp (2*constant C A)*b.a.T (b.j i)^2*(1/gaussMap^[i] x+1)^2 := by
  have hx := b.chain.point
  have hp := (hx.iter i).1.1
  have hr := (hx.iter (i+1)).1.1
  have ht := zero_lt_one.trans (b.chain.time_gt (b.j i))
  have he := log_le_log (Q_pos _ _) (Q_step x i).2
  have hl : (digits x i : ℝ) ≤ 1/gaussMap^[i] x := by
    rw [hx.nat_digit,hx.reciprocal]
    exact le_add_of_nonneg_right hr.le
  have hd := log_le_log (by positivity : 0 < (digits x i:ℝ)+1) (add_le_add_left hl 1)
  rw [log_mul (by positivity) (Q_pos _ _).ne'] at he
  rw [← log_le_log_iff (zero_lt_one.trans (b.chain.time_gt _)) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_exp,log_pow,log_pow]
  push_cast
  have h₁ := (b.chain.comparison (i+1)).1
  have h₂ := b.chain.exp_control i
  unfold Timing.reading Watch.time at h₁ h₂
  rw [b.initial] at h₁ h₂
  linarith only [hd,he,h₁,h₂]

end Sensor

namespace Sensor
open BianchiIX

variable {ι : Type} {s : Scale ι} {A C : ℝ}
  {x p : ι → ℝ} {b : ∀ i, Logbook A C (x i)} {k : ι → ℕ}

def Aligned (s : Scale ι) (b : ∀ i, Logbook A C (x i)) (k : ι → ℕ) (p : ι → ℝ) :=
  Epoch s (fun i => (b i).a) (fun i => (b i).j (k i)) C ∧
    ∃ X, Anchor s (fun i => (b i).a) (fun i => (b i).j (k i)) X ∧ Read s p (X.q-1)

theorem same {X : Core s.K}
    (e : Epoch s (fun i => (b i).a) (fun i => (b i).j (k i)) C)
    (m : Anchor s (fun i => (b i).a) (fun i => (b i).j (k i)) X) :
    Read s (fun i => gaussMap^[k i] (x i)) (X.q-1) ∧ 0 < X.q-1 ∧ X.q-1 < 1 := by
  have hx : X.q < 2 := m.decision.mpr (((Read.one s).half.le m.r
    (.of_forall fun i => ((b i).chain.right _).le)).lt_of_ne m.branch.symm)
  refine ⟨((m.shadow e).sub (Read.one s)).congr ?_,sub_pos.mpr m.sweep.ordered,
    sub_lt_iff_lt_add.mpr (by rwa [one_add_one_eq_two])⟩
  filter_upwards with i
  rw [(b i).chain.rank,add_sub_cancel_left]

theorem Aligned.bit (h : Aligned s b k p) :
    ∀ᶠ i in s.u, Deviation.bit (p i) = (b i).word (k i) := by
  obtain ⟨e,X,m,r⟩ := h
  obtain ⟨hx,hp,_⟩ := same e m
  have hb {y : ι → ℝ} (hy : Read s y (X.q-1)) :
      ∀ᶠ i in s.u, Deviation.bit (y i) = true ↔ X.q^2 < 2 := by
    have h₁ := (Read.one s).add hy
    rw [add_sub_cancel] at h₁
    filter_upwards [hy.positive hp,Pulse.compare (h₁.pow 2) (Read.two s) m.level]
      with i hi h'
    rw [Deviation.bit,decide_eq_true_iff,Deviation.median,← Cuts.bit hi]
    exact h'
  filter_upwards [hb r,hb hx] with i hi hu
  rw [(b i).word_eq]
  exact Bool.eq_iff_iff.mpr (hi.trans hu.symm)

theorem Aligned.next (h : Aligned s b k p) :
    Epoch s (fun i => (b i).a) (fun i => (b i).j (k i+1)) C := by
  obtain ⟨e,X,m,_⟩ := h
  obtain ⟨hx,hp,_⟩ := same e m
  refine ⟨e.control,e.height.mono fun i hi => hi.trans
    ((b i).a.time_mono.monotone ((b i).chain.increasing (Nat.lt_succ_self _)).le),?_⟩
  obtain ⟨_,ht⟩ := e.time
  have hu := ((Read.one s).div hx hp.ne').add (Read.one s)
  apply bounded (((Read.const s (exp (2*Timing.constant C A))).mul (ht.pow 2)).mul (hu.pow 2))
  filter_upwards with i
  rw [abs_of_pos (zero_lt_one.trans ((b i).chain.time_gt _))]
  exact adjacent (b i) (k i)

end Sensor

end
end Tidal.Letter
