import Tidal.Section.Train

open Set Filter Topology Real
namespace Tidal.Section
noncomputable section
open Turn State Flux MeasureTheory Shadow
open scoped Classical

/-! The exponential transverse estimate on the entire section,
including pairs from opposite sides of the minimum. -/

structure Late (c C α ν T : ℝ) : Prop where
  grow : ∀ t ≥ T, Large c C t
  strong : ∀ a : Train, Transverse.Polynomial a C → T ≤ a.T 0 →
    Transverse.Strong a C α ν
  lower : 1 ≤ ν
  upper : ν < α

variable {c C α ν T : ℝ} {u : Base} {l m : ℝ}

theorem late (c C : ℝ) (hl : 1 ≤ ν) (hv : ν < α) (hu : α < 2) :
    ∀ᶠ T in atTop, Late c C α ν T := by
  filter_upwards [eventually_large c C,Transverse.eventually_strong C hl hv hu]
    with T hT hS using ⟨hT,hS,hl,hv⟩

open Selection (z)
variable (h : Late c C α ν (u 0)) (hc : 0 < c)
include h hc

theorem Late.run {a : Train} (hl : l ∈ E c C u)
    (ha : Selection.Launch a (Selection.datum u l)) :
    Transverse.Strong a C α ν ∧ ∀ i, 1 ≤ a.T i*|a.r i-cutLevel| := by
  obtain ⟨hp,he⟩ := polynomials hc ha hl h.grow
  exact ⟨h.strong a hp ha.T_eq.ge,he⟩

theorem Late.lip (hl : l ∈ E c C u) (hm : m ∈ E c C u) :
    |(z u m-r u m)-(z u l-r u l)| ≤ exp (-(ν*u 0))*|m-l| := by
  obtain ⟨a,ha⟩ := launch hc hl
  obtain ⟨b,hb⟩ := launch hc hm
  have he := (h.run hc hm hb).1.lipschitz (h.run hc hl ha).1 (same hb ha)
  rw [ha.angle_eq,hb.angle_eq,reading_eq_r ha,reading_eq_r hb,
    Transverse.delta,log_at ha,log_at hb,hb.T_eq] at he
  exact he

theorem Late.law (hl : l ∈ E c C u) :
    z u l ∈ Ioo (0:ℝ) 1 ∧ Irrational (z u l) ∧ |z u l-r u l| ≤ exp (-(u 0)) := by
  obtain ⟨a,ha⟩ := launch hc hl
  have hs := (h.run hc hl ha).1
  rw [Selection.z,← ha.angle_eq,← reading_eq_r ha]
  refine ⟨hs.regular.exactPhase _,hs.regular.irrational _,(hs.shadow 0).trans ?_⟩
  have hp : 0 < u 0 := by linarith [(h.grow _ le_rfl).time]
  rw [ha.T_eq]
  exact exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_left hp.le (h.lower.trans h.upper.le)))

theorem Late.upper_bound (hl : l ∈ E c C u) (hm : m ∈ E c C u) :
    |z u m-z u l| ≤ (1+exp (-(ν*u 0)))*|m-l| := by
  have he := h.lip hc hl hm
  have hr := secant (speed_ne hc hl) l m
  rw [show z u m-z u l = r u m-r u l+((z u m-r u m)-(z u l-r u l)) by ring,
      add_mul,one_mul]
  exact (abs_add_le ..).trans (add_le_add hr he)

end
end Tidal.Section
