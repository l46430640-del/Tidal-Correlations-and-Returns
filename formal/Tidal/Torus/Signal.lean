import Tidal.Torus.Metric
import Tidal.Causal.Reach

open Set Filter Topology Real
namespace Tidal.Torus
noncomputable section
open Tidal.Frame Tidal.Weaver Tidal.Vacuum
open scoped Classical ContDiff

/-! Causal curves on the compact quotient. Only local lifts are
required, and the velocity inequality holds almost everywhere. -/

open MeasureTheory Causal
abbrev Event := ℝ × Space

def represents (p : Point) (z : Event) : Prop := p.1 = z.1 ∧ base p.2 = z.2.1

theorem represent (z : Event) : ∃ p, represents p z := by
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective z.2.1
  exact ⟨(z.1,x),rfl,hx⟩

def velocity (T θ x y : ℝ → ℝ) (t : ℝ) : Frame.Vector :=
  ⟨deriv T t,deriv x t,deriv y t,deriv θ t⟩

variable {g : Weaver.Metric} {a b A : ℝ} {γ : ℝ → Event} {p q : Point}

def clock (γ : ℝ → Event) (t : ℝ) := (γ t).1

def segment (s : Cylinder g) (γ : ℝ → Event) (a b : ℝ) : Prop :=
  ∃ θ x y : ℝ → ℝ,
    (∀ t ∈ Icc a b, point (θ t,x t,y t) = (γ t).2) ∧
    AbsolutelyContinuousOnInterval (clock γ) a b ∧
    AbsolutelyContinuousOnInterval θ a b ∧
    AbsolutelyContinuousOnInterval x a b ∧
    AbsolutelyContinuousOnInterval y a b ∧
    ∀ᵐ t : ℝ, t ∈ Icc a b →
      let v := velocity (clock γ) θ x y t
      0 ≤ v.o ∧ metric s (exp_pos (-clock γ t)) (γ t).2 v v ≤ 0

def signal (s : Cylinder g) (γ : ℝ → Event) (a b : ℝ) : Prop :=
  a ≤ b ∧ ∀ t : Icc a b, ∃ U : Set (Icc a b), IsOpen U ∧ t ∈ U ∧
    ∀ i j : Icc a b, i ≤ j → Icc i j ⊆ U → segment s γ i j

theorem phase {x y : ℝ} (h : base x = base y) : sin x = sin y := by
  obtain ⟨n,rfl⟩ := (modulo x y).mp h
  exact (sin_add_int_mul_two_pi x n).symm

variable {s : Cylinder g}

theorem segment.reaches (h : segment s γ a b) (hab : a ≤ b)
    (hp : represents p (γ a)) (hq : represents q (γ b)) :
    Causal.reaches s A p q := by
  obtain ⟨θ,x,y,he,hT,hθ,_,_,hv⟩ := h
  refine .single (.inl ⟨clock γ,θ,a,b,⟨hab,hT,hθ,?_⟩,hp.1.symm,hq.1.symm,
    phase ((congrArg Prod.fst (he a (left_mem_Icc.mpr hab))).trans hp.2.symm),
    phase ((congrArg Prod.fst (he b (right_mem_Icc.mpr hab))).trans hq.2.symm)⟩)
  filter_upwards [hv] with t ht he'
  obtain ⟨hu,hw⟩ := ht he'
  refine ⟨velocity (clock γ) θ x y t,rfl,rfl,hu,?_⟩
  rw [← he t he'] at hw
  exact hw

/-- Compactness suffices; there is no bound on how often the
observer or the signal winds around any of the circles. -/
theorem signal.reaches (h : signal s γ a b) (hp : represents p (γ a)) (hq : represents q (γ b)) :
    Causal.reaches s A p q := by
  choose U ho ht hs using h.2
  obtain ⟨t,h0,hm,⟨m,hb⟩,hc⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc h.1 ho (fun z _ => mem_iUnion.mpr ⟨z,ht z⟩)
  have leg (i : ℕ) : segment s γ (t i) (t (i+1)) := by
    obtain ⟨j,hj⟩ := hc i
    exact hs j _ _ (hm (Nat.le_succ _)) hj
  have go (n : ℕ) : ∀ r, represents r (γ (t (n+1))) → Causal.reaches s A p r := by
    induction n with
    | zero =>
      intro r hr
      exact (leg 0).reaches (hm (Nat.le_succ _)) (by rwa [h0]) hr
    | succ i ih =>
      intro r hr
      obtain ⟨u,hu⟩ := represent (γ (t (i+1)))
      exact (ih u hu).trans ((leg (i+1)).reaches (hm (Nat.le_succ _)) hu hr)
  exact go m q (by rwa [hb _ (Nat.le_succ m)])

def sends (s : Cylinder g) (z w : Event) : Prop :=
  ∃ a b γ, signal s γ a b ∧ γ a = z ∧ γ b = w

theorem sends.reaches {z w : Event} (h : sends s z w) (hp : represents p z)
    (hq : represents q w) : Causal.reaches s A p q := by
  obtain ⟨_,_,_,l,rfl,rfl⟩ := h
  exact l.reaches hp hq

def event (p : Point) (u : Group2) : Event := (p.1,base p.2,u)

theorem proj (p : Point) (u : Group2) : represents p (event p u) := ⟨rfl,rfl⟩

end
end Tidal.Torus
