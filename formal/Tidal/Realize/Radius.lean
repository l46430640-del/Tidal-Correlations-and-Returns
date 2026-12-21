import Tidal.Realize.Order

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Realize
noncomputable section
open scoped NNReal

open Bounds Strip Jets Singular
variable {α : Type*} {s : Scale α} {A : α → ℝ} {m k : ℕ} {δ G : ℝ}
variable {d : α → Vector m}
variable {u : α × ℝ → Domain m → State} {Q : α × ℝ → Domain m → ℂ} {π : α → Params m}
variable {h : Input s A d δ G}
open LocalWave (Wave onRay)

/-- One inverse-power interval controls the entire initial jet. The lower
bound on the exponent lets us impose other radius restrictions at once. -/
theorem Solved.jet_radius (q : Solved h u Q π) (c : α → ℝ) (l : ℝ) :
    ∃ K, l ≤ K ∧ ∀ᶠ i in s.l, ∀ x, |x| ≤ s.size (-K) i → ∀ j : Option Field, ∀ n : ℕ,
      |iteratedDeriv n (measured (onRay u Q π c i) (A i) j) x| ≤
        n.factorial * s.size K i ^ (n+1) := by
  let F (i : α) (z : ℂ) (j : Option Field) := reading A u j i (z,π i)
  have ht : Tame s F := Tame.vector fun j => (q.datum j).tame.slice q.small h.late
  obtain ⟨a,b,hu⟩ := Tame.uniform.mp ht
  obtain ⟨d,_,hd⟩ := Scale.closed (q.measurements c)
  let K := max (max l d) (max (1-a) b)
  have h₁ : d ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have h₂ : -K ≤ a-1 := by
    rw [neg_le,neg_sub]
    exact (le_max_left (1-a) b).trans (le_max_right _ _)
  have h₃ : b ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,(le_max_left _ _).trans (le_max_left _ _),?_⟩
  filter_upwards [hu,hd,s.nonneg,s.enlarge a 3] with i hi he hs ha x hx j n
  rw [jet_congr (he x (hx.trans (Scale.mono hs (neg_le_neg h₁))) j) n]
  have hr : 2 * s.size (-K) i < s.size a i := by
    linarith [Scale.mono hs h₂,s.pos (-K) i]
  have hf z (hz : ‖z‖ < s.size a i) :
      DifferentiableAt ℂ (fun z => F i z j) z ∧ ‖F i z j‖ ≤ s.size K i :=
    ⟨differentiableAt_pi.mp (hi _ hz).1 j,
      (norm_le_pi_norm _ j).trans ((hi _ hz).2.trans (Scale.mono hs h₃))⟩
  refine (all_orders (s.pos _ _) hx hr hf n).trans ?_
  rw [s.neg,inv_pow,div_inv_eq_mul,pow_succ',mul_assoc]

/-- The same solution attains any prescribed power of terminal accuracy
after shrinking its interval. The exponent never depends on the order
of differentiation. -/
theorem Solved.analytic_result (H : Solved h u Q π) (b : α → ℝ) (j : ℝ) :
    ∃ K, 0 < K ∧ ∀ᶠ i in s.l,
      let w := onRay u Q π (gauge Q π A b) i
      Result (d i) (A i) (b i) (s.size (-K) i) (s.size K i) δ (s.size j i) 0 w
        (param d A π i) (terminalDensity d A π i) (gauge Q π A b i) ∧
      RegularOn (A i) (s.size (-K) i) w ∧
      ∀ x, |x| ≤ s.size (-K) i → ∀ f : Option Field, ∀ n : ℕ,
        |iteratedDeriv n (measured w (A i) f) x| ≤ n.factorial * s.size K i ^ (n+1) := by
  obtain ⟨r,hr,h'⟩ := H.result b 0 j
  obtain ⟨l,hl⟩ := H.regular_on (gauge Q π A b)
  obtain ⟨K,hK,hc⟩ := H.jet_radius (gauge Q π A b) (max r (-l))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hK
  refine ⟨K,hr.trans_le h₁,?_⟩
  filter_upwards [h',hl,hc,s.nonneg] with i hi he hj hs
  obtain ⟨R,hR,hreg⟩ := he
  exact ⟨hi.reduce (Scale.mono hs (neg_le_neg h₁)) (Scale.mono hs h₁) (s.pos _ _).le,
    ⟨R,(Scale.mono hs (neg_le.mpr h₂)).trans_lt hR,hreg⟩,hj⟩

theorem analytic_prescription (h : Input s A d δ G) (b : α → ℝ) (j : ℝ) :
    ∃ K, 0 < K ∧ ∀ᶠ i in s.l, ∃ w q N B,
      Result (d i) (A i) (b i) (s.size (-K) i) (s.size K i) δ (s.size j i) 0 w q N B ∧
      RegularOn (A i) (s.size (-K) i) w ∧
      ∀ x, |x| ≤ s.size (-K) i → ∀ f : Option Field, ∀ n : ℕ,
        |iteratedDeriv n (measured w (A i) f) x| ≤ n.factorial * s.size K i ^ (n+1) := by
  obtain ⟨u,Q,π,H⟩ := h.solve
  obtain ⟨K,hK,h'⟩ := H.analytic_result b j
  exact ⟨K,hK,h'.mono fun i hi => ⟨_,_,_,_,hi⟩⟩

end
end Tidal.Realize
