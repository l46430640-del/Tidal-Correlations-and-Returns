import Tidal.Realize.Endstate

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
open Endpoint

def interval (r : ℝ) := Icc (-r) r

/-- All conclusions on the same closed interval. The error in the limiting
Kasner parameter can be made smaller than any fixed negative power of
the input scale, by narrowing the interval by a fixed power. -/
structure Result (v : Vector m) (a b r C δ ε : ℝ) (k : ℕ)
    (w : Wave) (q N : ℝ → ℝ) (B : ℝ) : Prop where
  model : LocalModel v a b r C k w
  limit : Settles w (interval r) q N B
  nonflat : Nonflat w (interval r) q
  gap : ∀ x ∈ interval r, 2 + δ/2 < 2 * q x
  accuracy : ∀ x ∈ interval r, |q x - goal v| ≤ ε

namespace Solved
variable (q : Solved h u Q π)
include q

theorem result (b : α → ℝ) (k : ℕ) (j : ℝ) :
    ∃ K, 0 < K ∧ ∀ᶠ i in s.l,
      Result (d i) (A i) (b i) (s.size (-K) i) (s.size K i) δ (s.size j i) k
        (onRay u Q π (gauge Q π A b) i) (param d A π i)
        (terminalDensity d A π i) (gauge Q π A b i) := by
  let c := gauge Q π A b
  obtain ⟨l,hl,hm⟩ := q.local_model b k
  obtain ⟨r,_,hr⟩ := Scale.closed
    ((q.limit c).and (q.regular.and (q.final_speed.and (q.close j))))
  let K := max l r
  refine ⟨K,hl.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hm,hr,s.nonneg] with i hi he hs
  have h₁ : s.size (-K) i ≤ s.size (-l) i := Scale.mono hs (neg_le_neg (le_max_left _ _))
  have h₂ : s.size (-K) i ≤ s.size (-r) i := Scale.mono hs (neg_le_neg (le_max_right _ _))
  have hd x (hx : x ∈ interval (s.size (-K) i)) := he x ((abs_le.mpr hx).trans h₂)
  have H : Settles (onRay u Q π c i) (interval (s.size (-K) i)) (param d A π i)
      (terminalDensity d A π i) (c i) :=
    ⟨isCompact_Icc,fun x hx => by linarith [(hd x hx).2.2.1,h.margin],
      fun _ _ => Real.exp_pos _,fun x hx => (hd x hx).2.1.1,fun x hx => (hd x hx).2.1.2,
      fun x hx => (hd x hx).1⟩
  exact ⟨hi.shrink h₁ (Scale.mono hs (le_max_left _ _)) (s.pos _ _).le,H,H.nonflat,
    fun x hx => (hd x hx).2.2.1,fun x hx => (hd x hx).2.2.2⟩

end Solved

/-- The local prescription theorem, for arbitrary families of finite
real data and arbitrary assigned values of the initial potential. -/
theorem prescription (h : Input s A d δ G) (b : α → ℝ) (k : ℕ) (j : ℝ) :
    ∃ K, 0 < K ∧ ∀ᶠ i in s.l, ∃ w q N B,
      Result (d i) (A i) (b i) (s.size (-K) i) (s.size K i) δ (s.size j i) k w q N B := by
  obtain ⟨u,Q,π,H⟩ := h.solve
  obtain ⟨K,hK,hr⟩ := H.result b k j
  exact ⟨K,hK,hr.mono fun _ hi => ⟨_,_,_,_,hi⟩⟩

end
end Tidal.Realize
