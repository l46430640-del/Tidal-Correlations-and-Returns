import Tidal.Sharp.Tail

open Set Filter Topology Real
namespace Tidal.Sharp
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse Spectral
open scoped Classical

/-! Compare a rational with the phase through the *observed* inverse
branch. A small linear form can grow only at the expense of its integer
coefficient. The same factor controls the loss of the physical clock. -/

def weight (m : ℕ) : ℝ := 2*m-1

theorem weight_one {m : ℕ} (hm : 0 < m) : 1 ≤ weight m := by
  unfold weight
  have hh : (1:ℝ) ≤ m := by exact_mod_cast hm
  linarith

theorem descend {m n : ℕ} (hn : 0 < n) (hmn : n < m) {x y r : ℝ}
    (hy : y ∈ Ioo (0:ℝ) 1) (hx : x = Shadow.inv r y) :
    ∃ l k : ℕ, 0 < k ∧ 0 < l ∧ l+k = m ∧
      |(l:ℝ)*y-k| = (1+y)*|(m:ℝ)*x-n| := by
  have hp := hy.1
  rw [hx,Shadow.inv]
  split
  · refine ⟨m-n,n,hn,by omega,by omega,?_⟩
    rw [Nat.cast_sub hmn.le]
    have he : ((m:ℝ)-n)*y-n = (1+y)*(m*(y/(1+y))-n) := by field_simp; ring
    rw [he,abs_mul,abs_of_pos (by positivity : 0 < 1+y)]
  · refine ⟨n,m-n,by omega,hn,by omega,?_⟩
    rw [Nat.cast_sub hmn.le]
    have he : (n:ℝ)*y-(m-n) = -((1+y)*(m*(1/(1+y))-n)) := by field_simp; ring
    rw [he,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 1+y)]

theorem transfer {l m k : ℕ} (hk : 0 < k) (hl : l+k = m)
    {D y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1)
    (hd : 4*weight m*D < 1) (he : |(l:ℝ)*y-k| = (1+y)*D) :
    weight l * (1+y) ≤ weight m := by
  have hw := weight_one (show 0 < m by omega)
  have h0 : (l:ℝ)+k = m := by exact_mod_cast hl
  have h1 : (l:ℝ)+1 ≤ m := by exact_mod_cast (show l+1 ≤ m by omega)
  have h2 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hd' : 0 ≤ D := nonneg_of_mul_nonneg_right
    ((abs_nonneg _).trans he.le) (by linarith [hy.1])
  have he' : |(l:ℝ)*y-k| ≤ 2*D := by
    rw [he]
    exact mul_le_mul_of_nonneg_right (by linarith [hy.2]) hd'
  have h3 : 4*D ≤ y := by
    have h4 := (abs_le.mp he').1
    apply le_of_mul_le_mul_left _ (show 0 < weight m by linarith)
    unfold weight at *
    linarith only [hd,h4,h2,mul_le_mul_of_nonneg_right h1 hy.1.le,hy.1,
      mul_le_mul_of_nonneg_right h1 hd',mul_nonneg (Nat.cast_nonneg (α := ℝ) l) hd']
  unfold weight
  linarith only [h0,(abs_le.mp he').2,h3]

def potential (a : Train) (j : ℕ) :=
  Shadow.base a.H a.r j - 18*a.B (3/2) j

variable {a : Train} {C : ℝ}

theorem pays (h : Controlled a C) (j : ℕ) :
    potential a j ≤ potential a (j+1) + 2*log (1+Shadow.phase a.r (j+1)) := by
  unfold potential
  linarith only [(abs_le.mp (energy_clock h.late j)).1]

theorem reduce (h : Controlled a C) (j : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ i ≥ j, Shadow.phase a.r i ≤ 4*weight m*|(m:ℝ)*Shadow.phase a.r j-n| ∧
      potential a j ≤ potential a i + 2*log (weight m) + 2*log 2 := by
  induction m using Nat.strong_induction_on generalizing j n with
  | h m ih =>
    have hw := weight_one hm
    have hlog := log_nonneg hw
    have hlog' := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    have hx := h.late.regular.exactPhase j
    have hy := h.late.regular.exactPhase (j+1)
    have hi := recurrence a.r j
    by_cases hmn : m ≤ n
    · refine ⟨j+1,Nat.le_succ _,?_,?_⟩
      · have hb : Shadow.phase a.r (j+1) ≤ 2*(1-Shadow.phase a.r j) := by
          rw [hi,Shadow.inv]
          have hp := hy.1
          split <;> field_simp <;> nlinarith [hy.2]
        have hn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
        have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
        linarith only [hb,mul_le_mul_of_nonneg_right hm' (sub_nonneg.mpr hx.2.le),
          hn',neg_le_abs (m*Shadow.phase a.r j-(n:ℝ)),
          mul_le_mul_of_nonneg_right hw (abs_nonneg (m*Shadow.phase a.r j-(n:ℝ))),hy.1]
      · linarith only [hlog,pays h j,log_le_log
          (show 0 < 1+Shadow.phase a.r (j+1) by linarith [hy.1])
          (show 1+Shadow.phase a.r (j+1) ≤ 2 by linarith [hy.2])]
    by_cases hd : 4*weight m*|(m:ℝ)*Shadow.phase a.r j-n| < 1
    · obtain ⟨l,k,hk,hl,he,hd'⟩ := descend hn (lt_of_not_ge hmn) hy hi
      have hu := transfer hk he hy hd hd'
      obtain ⟨i,hi',hv,hp⟩ := ih l (by omega) (j+1) hl hk
      refine ⟨i,by omega,hv.trans ?_,?_⟩
      · rw [hd']
        linarith only [mul_le_mul_of_nonneg_right hu (abs_nonneg (m*Shadow.phase a.r j-(n:ℝ)))]
      · have hl' := zero_lt_one.trans_le (weight_one hl)
        have hy' : 0 < 1+Shadow.phase a.r (j+1) := by linarith [hy.1]
        have h₀ := log_le_log (mul_pos hl' hy') hu
        rw [log_mul hl'.ne' hy'.ne'] at h₀
        linarith only [pays h j,h₀,hp]
    exact ⟨j,le_rfl,hx.2.le.trans (le_of_not_gt hd),by linarith only [hlog,hlog']⟩

end
end Tidal.Sharp
