import Tidal.Arrivals.Assignment

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Universal
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot FreeFall
open scoped ContDiff ENat ENNReal Classical
variable {s r : Model} {μ q : Plane} {p : Point} {h : Form} {B t x E d a b c D κ θ P C : ℝ}
  {γ : ℝ → Plane} {α : ℝ → ℝ} {G W : World} {o : Turn.Orbit}
  {S J : Set ℝ} {m : Charge} {f : ℝ → ℝ}
open Arrivals

variable {ε L : ℝ} {k : ℕ} {V : Plane → Prop} {S₀ : Set ℝ}

/-- Rational step functions on equally spaced arcs. -/
abbrev Mesh := Σ n : ℕ, Fin n → ℚ

def read (u : Mesh) (i : ℕ) : ℝ := if h : i < u.1 then u.2 ⟨i,h⟩ else 0
def trace (P : ℝ) (u : Mesh) (x : ℝ) := read u ⌊x/(P/u.1)⌋₊

theorem measured (P : ℝ) (u : Mesh) : Measurable (trace P u) :=
  (measurable_of_countable (read u)).comp (measurable_id.div_const _).nat_floor

theorem catalogue : ∃ w : ℕ → Mesh, ∀ u k, ∃ n ≥ k, w n = u := by
  have : Nonempty Mesh := ⟨⟨1,fun _ => 0⟩⟩
  obtain ⟨g,hg⟩ := exists_surjective_nat Mesh
  refine ⟨fun n => g (Nat.unpair n).1,fun u k => ?_⟩
  obtain ⟨i,rfl⟩ := hg u
  exact ⟨Nat.pair i k,Nat.right_le_pair ..,by simp⟩

theorem approximate (hp : 0 < P) {K : Set ℝ} (hc : IsCompact K)
    (hf : ContinuousOn f K) (hε : 0 < ε) :
    ∃ u : Mesh, ∀ x ∈ K ∩ Ico 0 P, |trace P u x - f x| < ε := by
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hf) _ (half_pos hε)
  obtain ⟨N,w,hw,hw',hn⟩ := Prescription.narrow hp hd
  have has (i : Fin N) : ∃ r : ℚ, ∀ x ∈ K, x ∈ Prescription.tile w i → |r-f x| < ε := by
    by_cases hh : ∃ x ∈ K, x ∈ Prescription.tile w i
    · obtain ⟨y,hy,hy'⟩ := hh
      obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show f y < f y+ε/2 by linarith)
      refine ⟨r,fun x hx hx' => ?_⟩
      have hf' := h y hy x hx ((Prescription.close hy' hx').trans_lt hw')
      rw [Real.dist_eq,abs_lt] at hf'
      rw [abs_lt]
      constructor <;> linarith only [hr,hr',hf',hε]
    exact ⟨0,fun x hx hx' => (hh ⟨x,hx,hx'⟩).elim⟩
  choose r hr using has
  refine ⟨⟨N,r⟩,fun x hx => ?_⟩
  have hN : 0 < (N:ℝ) := pos_of_mul_pos_left (hn.symm ▸ hp : 0 < N*w) hw.le
  have he : P/N = w := (div_eq_iff hN.ne').mpr (hn.symm.trans (mul_comm ..))
  have hx' := hx.2
  have ha := div_nonneg hx'.1 hw.le
  have hb : ⌊x/w⌋₊ < N := (Nat.floor_lt ha).mpr ((div_lt_iff₀ hw).mpr (hn ▸ hx'.2))
  change |read ⟨N,r⟩ ⌊x/(P/N)⌋₊ - f x| < ε
  rw [he,read,dif_pos hb]
  exact hr ⟨_,hb⟩ x hx.1 ⟨(le_div_iff₀ hw).mp (Nat.floor_le ha),
    ((div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (x/w))).le⟩

end
end Tidal.Universal
