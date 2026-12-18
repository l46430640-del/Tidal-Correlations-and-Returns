import Tidal.Assembly.Delay

open Set Filter Topology Real
namespace Tidal.Letter.Assembly
noncomputable section

/-- A single distribution of guesses can hit a prescribed tolerance
around only so many of a consecutive list of dates. -/
theorem count_guesses (P : ℕ → ℝ) (hp : ∀ t, 0 ≤ P t)
    (hm : ∀ I : Finset ℕ, ∑ t ∈ I, P t ≤ 1) (r q k : ℕ) :
    ∃ j : Fin (q+1), (q+1:ℝ)*(∑ t ∈ Finset.Icc (r+j.val-k) (r+j.val+k), P t) ≤ 2*k+1 := by
  let A := Finset.range (r+q+k+1)
  let I j := Finset.Icc (r+j-k) (r+j+k)
  let J := Finset.range (q+1)
  have hb (j) (hj : j ∈ J) :
      ∑ t ∈ I j, P t = ∑ t ∈ A, if t ∈ I j then P t else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext t
    simp [A,I]
    have := Finset.mem_range.mp hj
    omega
  have hu (t) : (∑ j ∈ J, if t ∈ I j then P t else 0) ≤ (2*k+1:ℝ)*P t := by
    have hj : J.filter (fun j => t ∈ I j) ⊆ Finset.Icc (t-r-k) (t+k-r) := by
      intro j hh
      simp [I] at hh
      rw [Finset.mem_Icc]
      omega
    have hh : (J.filter (fun j => t ∈ I j)).card ≤ 2*k+1 :=
      (Finset.card_le_card hj).trans (by rw [Nat.card_Icc]; omega)
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (hp _)
  have hs : (∑ j ∈ J, ∑ t ∈ I j, P t) ≤ 2*k+1 := by
    rw [Finset.sum_congr rfl hb,Finset.sum_comm]
    refine (Finset.sum_le_sum (fun t _ => hu t)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (by positivity) (hm A)
  by_contra! he
  have ht : (∑ _j ∈ Finset.range (q+1), (2*k+1:ℝ)) <
      ∑ j ∈ Finset.range (q+1), (q+1:ℝ)*(∑ t ∈ I j, P t) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr
      (by omega : q+1 ≠ 0)) (fun j hj => he ⟨j,Finset.mem_range.mp hj⟩)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum,
    Nat.cast_add,Nat.cast_one] at ht
  exact ht.not_ge (mul_le_mul_of_nonneg_left hs (by positivity))

variable {δ d C σ B η Z ε x y : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {R a n s q : ℕ} {l : Fin (q+1) → S}

theorem Candidate.guesses
    (h : ∀ j, N.Candidate R B η ε Z x y (l j) a n (n+(s+1)+j.val))
    (P : ℕ → ℝ) (hp : ∀ t, 0 ≤ P t) (hm : ∀ I : Finset ℕ, ∑ t ∈ I, P t ≤ 1) (k : ℕ) :
    ∃ j, let g := (N.positions (l j) ε).1
      (q+1:ℝ)*(∑ t ∈ Finset.Icc (g-k) (g+k), P t) ≤ 2*k+1 := by
  obtain ⟨j,hj⟩ := count_guesses P hp hm (n+(s+1)) q k
  refine ⟨j,?_⟩
  rw [(h j).positions]
  exact hj

end
end Tidal.Letter.Assembly
