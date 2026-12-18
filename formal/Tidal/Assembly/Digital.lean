import Tidal.Assembly.Minimax

open Set Filter Topology Real
namespace Tidal
noncomputable section
open BianchiIX Entropy Crossover Letter
open Alert (Rounded Value)

namespace Grid

def read (R : ℕ) (Z : ℝ) (nearest : Bool) (P : ℝ) :=
  let d := places R Z
  let v := display R d P
  (↑(if nearest then v.2 else v.1) : ℝ) / R^d

variable {R a i : ℕ} {A C d B η x Z P : ℝ}

theorem rounded (hR : 1 < R) (h : Value A C d B η x a P) {M Z : ℝ} (hz : M ≤ Z) (nearest : Bool) :
    Rounded A C d B η x M a (read R Z nearest P) := by
  refine ⟨P,h,le_trans ?_ (exp_le_exp.mpr (neg_le_neg hz))⟩
  cases nearest
  · exact (accuracy hR P Z).1
  exact (accuracy hR P Z).2.trans (half_le_self (exp_pos _).le)

theorem total {v w : ℕ → ℝ} {J : Finset ℕ} (hj : J ⊆ Finset.range (i+1))
    (h : ∀ a ∈ J, Coincide R Z (v a) (w a) (i-a)) :
    ∑ a ∈ J, |v a-w a| ≤ exp (-Z)/2 := by
  refine (Finset.sum_le_sum (fun a ha => (h a ha).error)).trans ?_
  rw [← Finset.sum_mul]
  have he : ∑ a ∈ J, (1/2:ℝ)^(i-a) ≤ 2 := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hj (by intros; positivity))
    exact (Finset.sum_range_reflect (fun k => (1/2:ℝ)^k) (i+1)).trans_le (geometric i)
  linarith only [mul_le_mul_of_nonneg_right he (exp_pos (-Z)).le]

end Grid

open Grid (Coincide display places read)
open Budget (Protocol probe stride limit)
open Echo (splitAt)

variable {R i k T : ℕ} {A C d B η x y z w Z ε b p c : ℝ}

/-- The same first success rule can be run on the actual integer displays
in any fixed radix. Truncation and nearest rounding may be interleaved. -/
theorem Budget.Protocol.digital (h : Protocol A C d B η x y ε p c T)
    (hR : 1 < R) (hz : p*log (m ε) ≤ Z) (P Q : ℕ → ℝ) (u v : ℕ → Bool)
    (hv : ∀ j ≤ T, Value A C d B η x (probe x (m ε) p c j) (P j) ∧
      Value A C d B η y (probe y (m ε) p c j) (Q j)) :
    let M := p*log (m ε)
    let r j := read R Z (u j) (P j)
    let s j := read R Z (v j) (Q j)
    ∃ i ≤ limit p c, First (fun j => Alert.accepts M (r j) (s j)) i ∧
      let a := probe x (m ε) p c i
      ∃ j k, Alert.Found Prod.fst (r i) (s i) (4*exp (-M)) j ∧
        Alert.Found Prod.snd (r i) (s i) (4*exp (-M)) k ∧
        a+j = gap x y ∧ a+k = splitAt x y ∧ stride c (m ε) ≤ j ∧ stride c (m ε) ≤ k ∧
        (∀ w, probe x (m ε) p c T+w ≤ Budget.joint x y → w ≤ j ∧ w ≤ k) ∧
        ∀ (g : Weaver.Metric) (e : Logbook A C x) (l : Logbook A C y)
          (f : Axes e) (t : Axes l), Readings g f → Readings g t →
            Scan.Prediction (f.signal g) (t.signal g) a (r i) (s i) (4*exp (-M)) := by
  intro M r s
  obtain ⟨i,hi,hp⟩ := h.predict r s fun j hj =>
    ⟨Grid.rounded hR (hv j hj).1 hz (u j),Grid.rounded hR (hv j hj).2 hz (v j)⟩
  exact ⟨i,hi.trans h.bounded,hp⟩

/-- Even with an exact instrument, both integer displays agree at all
tested resolutions. The common real transcript also has small total error. -/
theorem Letter.Scan.Transcript.history {X : ℝ → ℂ} (h : Scan.Transcript R X x ε Z i) :
    (∀ a ≤ i, 2*log (m ε) ≤ a → ∀ j ≤ places R Z,
      display R j (Scan.phase X a) = display R j (gaussMap^[a] x)) ∧
    ∑ a ∈ (Finset.range (i+1)).filter (fun a : ℕ => 2*log (m ε) ≤ a),
      |gaussMap^[a] x-Scan.phase X a| ≤ exp (-Z)/2 := by
  refine ⟨fun a ha ht j hj => ((h.2 a ha ht).code j hj).symm,?_⟩
  exact Grid.total (R := R) (v := fun a => gaussMap^[a] x) (w := Scan.phase X)
    (Finset.filter_subset ..) fun a ha =>
      h.2 a (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ha).1))
        (Finset.mem_filter.mp ha).2

theorem Letter.Scan.Transcript.digits {X : ℝ → ℂ}
    (h : Scan.Transcript R X x ε (2*Streak.level 1 ε+b) i)
    (hm : 1 < m ε) :
    (∀ a ≤ i, 2*log (m ε) ≤ a → ∀ j ≤ places R (2*Streak.level 1 ε+b),
      display R j (Scan.phase X a) = display R j (gaussMap^[a] x)) ∧
    ∑ a ∈ (Finset.range (i+1)).filter (fun a : ℕ => 2*log (m ε) ≤ a),
      |gaussMap^[a] x-Scan.phase X a| ≤ exp (-b)/(m ε*log (m ε))^2/2 := by
  rw [← Budget.small_error hm]
  exact h.history

theorem Rival.Collision.total (h : Rival.Collision R A C d B η b ε x y z w i k)
    (P : ℕ → ℝ) (hp : ∀ a ≤ i, 2*log (m ε) ≤ a → ∃ t ∈ ({x,y,z,w} : Set ℝ),
      Value A C d B η t a (P a)) :
    ∑ a ∈ (Finset.range (i+1)).filter (fun a : ℕ => 2*log (m ε) ≤ a),
      |gaussMap^[a] x-P a| ≤ exp (-b)/(m ε*log (m ε))^2/2 := by
  rw [← Budget.small_error h.late]
  apply Grid.total (R := R) (v := fun a => gaussMap^[a] x) (w := P) (Finset.filter_subset ..)
  intro a ha
  obtain ⟨ha,hm⟩ := Finset.mem_filter.mp ha
  have hi := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
  obtain ⟨t,ht,he⟩ := hp a hi hm
  exact h.readings a hi hm t ht _ he

end
end Tidal
