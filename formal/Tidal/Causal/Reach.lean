import Tidal.Causal.Signal

open Set Filter Topology Real
namespace Tidal.Causal
noncomputable section
open Tidal.Frame Turn Shadow Tidal.Data Tidal.Domain MeasureTheory
open scoped Classical ContDiff

open Weaver
variable {A β r C : ℝ} {o : Orbit} {g : Weaver.Metric} {p q : Point}

/-- Sin equality at joins allows all windings of the base circle.
The second alternative admits the area-parametrized paths as well. -/
def step (s : Cylinder g) (A : ℝ) (p q : Point) : Prop :=
  (∃ T θ a b, Ray g T θ a b ∧
    T a = p.1 ∧ T b = q.1 ∧ sin (θ a) = sin p.2 ∧ sin (θ b) = sin q.2) ∨
  Domain.connected (s.solution A) p q

def reaches (s : Cylinder g) (A : ℝ) := Relation.ReflTransGen (step s A)

theorem include_path {s : Cylinder g} (h : Domain.connected (s.solution A) p q) :
    reaches s A p q := .single (.inr h)

theorem preserves {s : Cylinder g} (h : Tail o C) (hβ : |β| = 1)
    (hb : Data.budget o o.a < r) (ht : o.T o.a ≤ p.1) (hs : Clear β r p)
    (hg : reaches s A p q) (c : ℝ) (hz : Match g o β r c) :
    o.T o.a ≤ q.1 ∧ Clear β r q := by
  induction hg with
  | refl => exact ⟨ht,hs⟩
  | tail _ hw ih =>
    rcases hw with ⟨T,θ,a,b,hr,ha,hb',hx,hy⟩ | hw
    · have hm := hr.mono (left_mem_Icc.mpr hr.order) (right_mem_Icc.mpr hr.order) hr.order
      have hu := ih.2
      unfold Clear at hu ⊢
      rw [← ha,← hx] at hu
      have hv := hr.stays s h hβ hb (ih.1.trans_eq ha.symm) hu c hz
      change 3*r + reach (T b) < β*sin (θ b) at hv
      rw [hb',hy] at hv
      exact ⟨((ih.1.trans_eq ha.symm).trans hm).trans_eq hb',hv⟩
    exact propagated h hβ hb ih.1 ih.2 hw c hz

open Selection
variable {δ d σ l ε c x y : ℝ} {u : Flux.Base}

theorem cones {s : Cylinder g} (h : Setup δ d C σ u)
    (hz : Global (s.solution (u 0)) (Domain.initial u c l (margin d) ε))
    (hl : l ∈ selected C σ u) (hr : l+ε ∈ selected C σ u)
    (hx : x ∈ first d) (hy : y ∈ second d)
    (hp : reaches s (u 0) (u 0,x) p) (hq : reaches s (u 0) (u 0,y) q) :
    Clear 1 (margin d) p ∧ Clear (-1) (margin d) q := by
  obtain ⟨a,ha⟩ := launch hl.1.1 (by rw [datum_eq]; rfl)
  obtain ⟨b,hb⟩ := launch hr.1.1 (by rw [datum_eq]; rfl)
  have hm := h.arcs.buffer
  have hu : Clear 1 (margin d) (u 0,x) := by
    simp only [Clear,one_mul]
    linarith [h.arcs.upper hx,h.small]
  have hv : Clear (-1) (margin d) (u 0,y) := by
    simp only [Clear,neg_one_mul]
    linarith [h.arcs.lower hy,h.small]
  constructor
  · exact (preserves (tail h.family hl ha) (by simp : |(1:ℝ)| = 1)
      ((launch_budget ha).trans_lt h.small) (launch_T ha).le hu hp c
      (fun _ hs _ hw => agreement (by simp : |(1:ℝ)| = 1) ha hs (tail h.family hl ha) hz
        (fun _ ht => cover_left hm ha ht c ε) hw)).2
  exact (preserves (tail h.family hr hb) (by simp : |(-1:ℝ)| = 1)
    ((launch_budget hb).trans_lt h.small) (launch_T hb).le hv hq c
    (fun _ hs _ hw => agreement (by simp : |(-1:ℝ)| = 1) hb hs (tail h.family hr hb) hz
      (fun _ ht => cover_right hm hb ht c) hw)).2

theorem isolated {s : Cylinder g} (h : Setup δ d C σ u)
    (hz : Global (s.solution (u 0)) (Domain.initial u c l (margin d) ε))
    (hl : l ∈ selected C σ u) (hr : l+ε ∈ selected C σ u)
    (hx : x ∈ first d) (hy : y ∈ second d)
    (hp : reaches s (u 0) (u 0,x) p) (hq : reaches s (u 0) (u 0,y) q) :
    ¬reaches s (u 0) p q ∧ ¬reaches s (u 0) q p := by
  have he {z : Point} (h₁ : reaches s (u 0) (u 0,x) z)
      (h₂ : reaches s (u 0) (u 0,y) z) : False := by
    obtain ⟨hc,hd⟩ := cones h hz hl hr hx hy h₁ h₂
    unfold Clear at hc hd
    linarith only [hc,hd,h.arcs.buffer,reach_pos z.1]
  exact ⟨fun h => he (hp.trans h) hq,fun h => he hp (hq.trans h)⟩

end
end Tidal.Causal
