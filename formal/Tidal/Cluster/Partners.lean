import Tidal.Cluster.Common
import Tidal.Cluster.Side

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

variable {x y d δ A T σ l V ε : ℝ} {a n p q s : ℕ} {C : Set ℝ} {v : ℕ → Bool}
  {D : Fin (q+1) → Set ℝ} {E : Set ℝ} {f : ℝ → ℝ}

theorem same_mesh (ha : Agree n x y) : mesh x n = mesh y n := by
  rw [mesh,mesh,same_Q ha]

theorem Ready.move (h : Ready d x A T n) (ha : Agree n x y) : Ready d y A T n :=
  ⟨h.small,h.count,h.lattice,h.fine,h.growth,(same_mesh ha).symm.trans_le h.tiny⟩

/-- At every date short of the last digit, the scale is still
large enough to move the right probe off all its rounding edges. -/
theorem Hit.scale {u : ℕ → Bool} (h : Hit u A T a a p x) (hn : n < p) : mesh x a ≤ T*mesh x n := by
  have hi := (pow_le_pow_left₀ (Q_pos ..).le
    (Q_mono x (show n ≤ p-1 by omega)) 2).trans h.penult
  have := Q_pos x a
  have := Q_pos x n
  rw [mesh,mesh]
  field_simp
  rwa [mul_comm _ T]

theorem Ready.loss (h : Ready d x A T a) (ha : a ≤ n) (hn : mesh x a ≤ T*mesh x n)
    (C : Set ℝ) : volume (fan x n C ∩ risk A (64*radius x a T) a a) ≤
      ENNReal.ofReal (10752*d*mesh x n) := by
  let P := mesh x a/(T*mesh x n)
  have ht := h.pos
  have h₁ := positive x a
  have h₂ := positive x n
  have hp : 0 < P := by unfold P; positivity
  have he : mesh x a/(P*T) = mesh x n := by unfold P; field_simp
  have hl : (a+1:ℝ)*P ≤ d*T :=
    (mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hn)).trans h.count
  have hs : risk A (64*radius x a T) a a ⊆ risk A (128*radius x a T) a a := by
    rintro z ⟨i,hi,hj,t,ht⟩
    exact ⟨i,hi,hj,t,ht.trans (mul_le_mul_of_nonneg_right
      (by linarith only [radius_pos x a h.pos]) (sq_nonneg _))⟩
  refine (measure_mono (inter_subset_inter_right _ hs)).trans ?_
  refine le_trans (short (zero_lt_one.trans_le h.lattice) h.pos hp
    (by linarith only [h.small]) h.fine hl (fun _ hy => ⟨hy.1,hy.2.1.mono ha⟩) ?_) ?_
  · intro y hy z hz
    rw [he,same_mesh hy.2.1]
    exact (Watch.diameter hy.1 hz.1 (agree hy.2.1.symm hz.2.1)).trans (len_bounds ..).2
  rw [he]

def partners (A T : ℝ) (C : Set ℝ) (l : ℝ) (a n : ℕ) (f : ℝ → ℝ) (D : Fin (q+1) → Set ℝ) :=
  shared (mesh (f l) n) l f D (fan (f l) n C)
    (risk A (64*radius (f l) a T) a a)

theorem Lane.partners (h : Lane v s q d δ C) (hσ : Streak.side σ n = 1)
    (hv : Scale.Supply V σ l E (D 0) f)
    (hd : 0 < d) (hr : Ready δ (f l) A T a) (ha : a ≤ n)
    (hn : mesh (f l) a ≤ T*mesh (f l) n)
    (hm : ∀ j, Abundant (D j) q d (2*mesh (f l) n)) (hg : 5 ≤ digit (f l) n) :
    ENNReal.ofReal (d*mesh (f l) n) ≤ volume (Cluster.partners A T C l a n f D) := by
  have hu := positive (f l) n
  refine common hv hd hu hm ?_ ?_ ((hr.loss ha hn C).trans (ENNReal.ofReal_le_ofReal
    (by gcongr; exact h.le)))
  · intro y hy
    have ht := h.bounds hv.chart.1 hσ hv.point hg hy
    exact ⟨lt_of_lt_of_le (by positivity) ht.1,ht.2⟩
  apply le_trans _ (fan_size _ _ h.meas)
  exact ENNReal.ofReal_le_ofReal (by linarith only [mul_le_mul_of_nonneg_right h.size hu.le])

theorem Lane.amplitude (h : Lane v s q d δ C) (hσ : Streak.side σ n = 1)
    (hv : Scale.Supply V σ l E (D 0) f)
    (hg : 5 ≤ digit (f l) n) (he : ε ∈ Cluster.partners A T C l a n f D) :
    ε ∈ Icc (mesh (f l) n/2048) (mesh (f l) n) := by
  have ht := h.bounds hv.chart.1 hσ hv.point hg he.2.2.1
  have hb := hv.chart.bounds hv.base (hv.allowed _ (he.2.1 0))
  rw [add_sub_cancel_left,abs_of_pos he.1.1] at hb
  have hp := positive (f l) n
  have hh : σ*(f (l+ε)-f l) = |f (l+ε)-f l| := by
    rw [← abs_of_nonneg ((by positivity : 0 ≤ mesh (f l) n/256).trans ht.1),abs_mul,
      show |σ| = 1 by rcases hv.chart.1 with h|h <;> rw [h] <;> norm_num,one_mul]
  rw [hh] at ht
  exact ⟨by linarith [ht.1,hb.2],by linarith [ht.2,hb.1]⟩

end
end Tidal.Cluster
