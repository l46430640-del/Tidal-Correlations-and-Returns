import Tidal.Cluster.Binary

open Set Filter Topology Real MeasureTheory
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

variable {x y θ α v U K σ : ℝ} {E S : Set ℝ} {f : ℝ → ℝ}

theorem orders (hs : Streak.Sign σ) :
    Choices σ (1/4096) (fun j i => Order j (i+1)) := by
  intro θ ht E z f ha
  filter_upwards [pivots ha hs ht] with i hi
  obtain ⟨l,hl⟩ := hi
  refine ⟨l,fun j => ⟨(hl j).1,(hl j).2.1,?_⟩⟩
  rintro _ rfl n hb hn hj ε he A C d B η y tr
  rw [div_mul_eq_mul_div,one_mul] at he
  obtain ⟨hy,ho⟩ := (hl j).2.2.order hs ht.2 he tr hb (Nat.lt_succ_of_le hn)
  exact ⟨Rival.origin tr.left tr.right hy hj,ho⟩

/-- At the same known first split p, the order of the two events can
be reversed without changing any input up to round p-(s+1). The two
trials coexist on as much of the amplitude interval as desired. -/
theorem fork (hf : Fiber S f K) (hs : Streak.Sign σ) (s : ℕ)
    (he : E ⊆ S) (hp : 0 < volume E) {D : ℝ → Set ℝ}
    (hD : ∀ l ∈ E, RightFull (D l)) {c : ℝ} (hc : c ≤ 2*((s:ℝ)+1)) (b : ℝ)
    {R : ℕ} (hR : 1 < R) (hv : 0 < v) (ha : α ∈ Ioo (0:ℝ) (1/2)) (n₀ : ℕ) :
    ∃ n ≥ n₀, ∃ x, Base x ∧ ∃ U ∈ Ioo (0:ℝ) v, ∃ J : Set ℝ, ENNReal.ofReal (2*(α*U)) ≤ volume J ∧
      ∃ l : Fin 2 → ℝ, (∀ j, l j ∈ E) ∧ ∀ ε ∈ J, ε ∈ Ioo (0:ℝ) U ∧ exp 1 ≤ m ε ∧
        2*log (m ε) ≤ n ∧ ∀ j, ε ∈ D (l j) ∧ ∀ A C d B η y,
        Rival.Trial A C d B η σ ε (f (l j)) y →
        Order j (n+(s+1)) (gap (f (l j)) y) (Echo.splitAt (f (l j)) y) ∧
          Fits R (budget c b ε) ε x (f (l j)) n ∧ Fits R (budget c b ε) ε x y n := by
  exact binary (by constructor <;> norm_num) (orders hs) hf hs s he hp hD hc b hR hv ha n₀

end
end Tidal.Cluster
