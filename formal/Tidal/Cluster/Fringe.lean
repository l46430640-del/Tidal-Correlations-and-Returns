import Tidal.Cluster.Scale

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

/-- Points whose last L+1 entries before index n approach a lattice
closely enough for an initial displacement of size h to matter. -/
def risk (A h : ℝ) (n L : ℕ) :=
  {x | ∃ a ≤ n, n-a ≤ L ∧ gaussMap^[a] x ∈ Grid.edge A (h*Q x a^2)}

variable {A h D x : ℝ} {n L : ℕ} {B : Set ℝ}

private theorem single (hA : 0 < A) (hh : 0 < h) (hd : h ≤ D)
    (hp : ∀ y ∈ B, Point y ∧ Agree n x y)
    (hw : ∀ y ∈ B, ∀ z ∈ B, |y-z| ≤ D)
    (a : ℕ) (ha : a ≤ n) :
    volume {y ∈ B | gaussMap^[a] y ∈ Grid.edge A (h*Q y a^2)} ≤
      ENNReal.ofReal ((20*A*D*Q x a^2+4)*h) := by
  let E := {y ∈ B | gaussMap^[a] y ∈ Grid.edge A (h*Q y a^2)}
  have hq := sq_pos_of_pos (Q_pos x a)
  have hD := hh.trans_le hd
  by_cases he : B.Nonempty
  · obtain ⟨u,hu⟩ := he
    have he {v w} (hv : v ∈ B) (hw : w ∈ B) :
        Q x a^2*|v-w| ≤ |gaussMap^[a] v-gaussMap^[a] w| ∧
        |gaussMap^[a] v-gaussMap^[a] w| ≤ 4*Q x a^2*|v-w| := by
      have hi := (hp v hv).2.mono ha
      rw [same_Q hi]
      exact gain (hp v hv).1 (hp w hw).1
        (fun i h => (hi i h).symm.trans ((hp w hw).2 _ (h.trans_le ha)))
    have hi : gaussMap^[a] '' E ⊆
        Resolution.near (gaussMap^[a] u) (4*Q x a^2*D) ∩ Grid.edge A (h*Q x a^2) := by
      rintro _ ⟨v,⟨hv,hv'⟩,rfl⟩
      refine ⟨?_,?_⟩
      · have hv₁ := (he hv hu).2.trans (mul_le_mul_of_nonneg_left (hw _ hv _ hu) (by positivity))
        exact ⟨by linarith only [(abs_le.mp hv₁).1],by linarith only [(abs_le.mp hv₁).2]⟩
      rwa [same_Q ((hp v hv).2.mono ha)]
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top).mp

    refine (Section.length_lower hq (S := E) (f := gaussMap^[a])
      (fun _ hv _ hz => (he hv.1 hz.1).1)).trans ((measure_mono hi).trans ?_)
    refine (Grid.fringe hA (by positivity) (by positivity) _).trans ?_
    rw [← ENNReal.ofReal_mul hq.le]
    apply ENNReal.ofReal_le_ofReal
    linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ A*h*(Q x a^2)^2 by positivity)]
  rw [not_nonempty_iff_eq_empty.mp he]
  simp

theorem fringe (hA : 0 < A) (hh : 0 < h) (hd : h ≤ D)
    (hp : ∀ y ∈ B, Point y ∧ Agree n x y)
    (hw : ∀ y ∈ B, ∀ z ∈ B, |y-z| ≤ D) (L : ℕ) :
    volume (B ∩ risk A h n L) ≤
      ENNReal.ofReal ((80*A*D*Q x n^2+4*(L+1:ℝ))*h) := by
  let J := Finset.Icc (n-L) n
  have he : B ∩ risk A h n L ⊆ ⋃ a ∈ J,
      {y ∈ B | gaussMap^[a] y ∈ Grid.edge A (h*Q y a^2)} := by
    rintro y ⟨hy,a,ha,hl,hg⟩
    exact mem_iUnion₂.mpr ⟨a,Finset.mem_Icc.mpr ⟨by omega,ha⟩,hy,hg⟩
  refine (measure_mono he).trans ((measure_biUnion_finset_le ..).trans
    ((Finset.sum_le_sum fun a ha => single hA hh hd hp hw a (Finset.mem_Icc.mp ha).2).trans ?_))
  have hc : (J.card:ℝ) ≤ L+1 := by
    exact_mod_cast (show J.card ≤ L+1 by unfold J; rw [Nat.card_Icc]; omega)
  have hD := hh.trans_le hd
  have hs : ∑ a ∈ J, Q x a^2 ≤ 4*Q x n^2 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _))
      (sum_sq x n)
    exact fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),← Finset.sum_mul,
    Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ hh.le
  linarith only [hc,mul_le_mul_of_nonneg_left hs (show 0 ≤ A*D by positivity)]

end
end Tidal.Cluster
