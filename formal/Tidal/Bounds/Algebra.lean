import Tidal.Bounds.Scale

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bounds
noncomputable section
open scoped NNReal

variable {α β : Type*} {s : Scale α} {t : Scale β} {i : α}
  {a b : ℝ}
variable {F : Type*} [NormedRing F] {f g : α → F}

theorem Bounded.mul (hf : Bounded s f) (hg : Bounded s g) :
    Bounded s (fun i => f i * g i) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b, ?_⟩
  filter_upwards [ha,hb] with i hi hj
  rw [Scale.plus]
  exact (norm_mul_le _ _).trans (mul_le_mul hi hj (norm_nonneg _) (s.pos _ _).le)

theorem Bounded.pow (hf : Bounded s f) (n : ℕ) : Bounded s (fun i => f i ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using Bounded.const s (1:F)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

variable {E : Type*} [NormedAddCommGroup E] {u v : α → E}

/-- A reciprocal loss is allowed but zeros are excluded eventually. -/
def Away (s : Scale α) (u : α → E) := ∃ a, ∀ᶠ i in s.l, s.size a i ≤ ‖u i‖

theorem Away.ne (hu : Away s u) : ∀ᶠ i in s.l, u i ≠ 0 := by
  obtain ⟨a,ha⟩ := hu
  exact ha.mono fun i hi => norm_pos_iff.mp ((s.pos a i).trans_le hi)

theorem Away.const (s : Scale α) {d : E} (hd : d ≠ 0) : Away s (fun _ => d) :=
  ⟨-1,(s.shrinks zero_lt_one).eventually (ge_mem_nhds (norm_pos_iff.mpr hd))⟩

theorem Away.mono (hu : Away s u) (h : ∀ᶠ i in s.l, ‖u i‖ ≤ ‖v i‖) : Away s v := by
  obtain ⟨a,ha⟩ := hu
  exact ⟨a,(h.and ha).mono fun _ hi => hi.2.trans hi.1⟩

theorem Away.congr (hu : Away s u) (h : u =ᶠ[s.l] v) : Away s v :=
  hu.mono (h.mono fun _ hi => le_of_eq (congrArg norm hi))

section
variable {K : Type*} [NormedField K] {y z : α → K}

theorem Away.inv (hy : Away s y) : Bounded s (fun i => (y i)⁻¹) := by
  obtain ⟨a,ha⟩ := hy
  refine ⟨-a, ?_⟩
  filter_upwards [ha] with i hi
  rw [Scale.neg,norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le (s.pos _ _) hi

theorem Bounded.div (hy : Bounded s y) (hz : Away s z) : Bounded s (fun i => y i / z i) := by
  simp_rw [div_eq_mul_inv]
  exact hy.mul hz.inv

theorem Away.mul (hy : Away s y) (hz : Away s z) : Away s (fun i => y i * z i) := by
  obtain ⟨a,ha⟩ := hy
  obtain ⟨b,hb⟩ := hz
  refine ⟨a+b, ?_⟩
  filter_upwards [ha,hb] with i hi hj
  rw [Scale.plus,norm_mul]
  exact mul_le_mul hi hj (s.pos _ _).le (norm_nonneg _)

theorem Away.div (hy : Away s y) (hz : Bounded s z) (hne : ∀ᶠ i in s.l, z i ≠ 0) :
    Away s (fun i => y i / z i) := by
  obtain ⟨a,ha⟩ := hy
  obtain ⟨b,hb⟩ := hz
  refine ⟨a-b, ?_⟩
  filter_upwards [ha,hb,hne] with i hi hj hk
  rw [Scale.minus,norm_div]
  exact (div_le_div_of_nonneg_left (s.pos _ _).le (norm_pos_iff.mpr hk) hj).trans
    (div_le_div_of_nonneg_right hi (norm_nonneg _))

end

/-- Change of indexing set that preserves the scale. -/
structure Over (s : Scale α) (t : Scale β) (p : β → α) : Prop where
  tends : Tendsto p t.l s.l
  log : ∀ i, t.log i = s.log (p i)

variable {p : β → α}

theorem Over.size (h : Over s t p) (a : ℝ) (i : β) : t.size a i = s.size a (p i) := by
  rw [Scale.size,Scale.size,h.log]

theorem Bounded.pull (hu : Bounded s u) (h : Over s t p) :
    Bounded t (fun i => u (p i)) := by
  obtain ⟨a,ha⟩ := hu
  refine ⟨a,?_⟩
  filter_upwards [h.tends.eventually ha] with j hj
  rwa [h.size]

theorem Away.pull (hu : Away s u) (h : Over s t p) :
    Away t (fun i => u (p i)) := by
  obtain ⟨a,ha⟩ := hu
  refine ⟨a,?_⟩
  filter_upwards [h.tends.eventually ha] with j hj
  rwa [h.size]

end
end Tidal.Bounds
