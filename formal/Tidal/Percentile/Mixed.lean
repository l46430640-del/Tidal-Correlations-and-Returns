import Tidal.Percentile.ScaleGap
import Tidal.Percentile.Median

open Set
namespace Tidal.Percentile
noncomputable section
open Letter Letter.Scan
open scoped Classical

variable {A C x r : ℝ} {b : Logbook A C x} {g : Weaver.Metric} {f : Axes b}
  {I : Finset ℕ} {c : ℕ → Cut}

private theorem tie (z : Readings g f) (h : Flat I (score (f.signal g) c) r)
    (s : ℝ) (a : Cut) :
    rate I (fun i => raw (f.signal g) c i = s ∧ c i = a) ≤ 2*r := by
  by_cases he : ∃ j, raw (f.signal g) c j = s ∧ c j = a
  · obtain ⟨j,hj,hj'⟩ := he
    refine (rate_mono ?_).trans (h.atom (score_unit z c j))
    intro i _ hi
    have hh := hi.1.trans hj.symm
    rw [raw,raw,hi.2,hj'] at hh
    have hs := order z a
    have hv := ((hs j i).mpr hh.ge).antisymm ((hs i j).mpr hh.le)
    simp only [score,hi.2,hj']
    exact hv
  push Not at he
  rw [rate_eq (Q := fun _ => False)
    (fun i _ => iff_false_intro fun hi => he i hi.1 hi.2)]
  have hr := (abs_nonneg _).trans (h 0)
  simp only [rate,Finset.filter_false,Finset.card_empty,Nat.cast_zero,zero_div]
  positivity

variable {s : ℝ}

theorem raw_mass (ht : s ≤ 1) (z : Readings g f) (h : Flat I (score (f.signal g) c) r) (hi : I.Nonempty) :
    s-4*r ≤ rate I (top I (raw (f.signal g) c) s) := by
  have hr := (abs_nonneg _).trans (h 0)
  refine top_lower _ ht (by positivity) (fun s => ?_) hi
  rw [show 4*r = 2*r+2*r by ring]
  refine (rate_cover ?_).trans (add_le_add (tie z h s .early) (tie z h s .late))
  intro i _ he
  cases c i
  · exact .inl ⟨he,rfl⟩
  exact .inr ⟨he,rfl⟩

theorem raw_near (hs : 0 < s) (ht : s ≤ 1/2) (z : Readings g f)
    (h : Flat I (score (f.signal g) c) r) (hi : I.Nonempty) :
    Within I (top I (raw (f.signal g) c) s) (fun i => score (f.signal g) c i ≤ s)
      (loss s+7*r) := by
  have hr := (abs_nonneg _).trans (h 0)
  rw [loss,show s-low s+7*r = s-low s+3*r+4*r by ring]
  obtain ⟨h₀,h₁⟩ := low_range hs
  apply bracket (z := pivot s) h ⟨h₀.le,h₁.le⟩ ht (by positivity)
    (raw_mass (by linarith) z h hi)
  · intro i hh
    apply (bridge hs ht z c i).mpr
    exact hh.trans (by cases c i <;> simp only [edge] <;> linarith)
  intro i hh
  exact ((bridge hs ht z c i).mp hh).trans
    (by cases c i <;> simp only [edge] <;> linarith)

theorem fixed_near (hs : s ∈ Icc (0:ℝ) 1) (z : Readings g f) (d : Cut)
    (h : Flat I (score (f.signal g) (fun _ => d)) r) (hi : I.Nonempty) :
    Within I (top I (height (f.signal g) d) s) (fun i => score (f.signal g) (fun _ => d) i ≤ s)
      (5*r) := by
  rw [show 5*r = 4*r+r by ring]
  refine top_near hs.1 ?_ (raw_mass hs.2 z h hi) (h.closed hs)
  intro i j h₀ h₁
  exact ((order z d i j).mpr h₀).trans h₁

private theorem mid : (0:ℝ) < 1/2 := by norm_num

/-- Use the announcement for a zero and the positive crossing for a one. -/
def switch (σ : ℝ → ℂ) (i : ℕ) : Cut :=
  if word σ (fun _ => .late) i then .late else .early

theorem switched (z : Readings g f) (i : ℕ) :
    let σ := f.signal g
    pivot (1/2) ≤ raw σ (switch σ) i ↔ split (score σ (switch σ)) (low (1/2)) i := by
  intro σ
  rw [bridge mid le_rfl z,split]
  have h₀ := bit_score z (switch σ) i
  have h₁ : switch σ i = if b.word i then .late else .early := by
    rw [switch,show σ = f.signal g from rfl,z.bits]
  rw [h₁]
  by_cases hh : b.word i = true
  · have he := h₀.mpr hh
    rw [if_pos hh,edge]
    exact ⟨Or.inl,fun h => h.resolve_right (fun e => he.not_ge e.1)⟩
  have he := not_lt.mp (mt h₀.mp hh)
  rw [if_neg hh,edge,show 2*((1:ℝ)/2) = 1 by norm_num]
  exact ⟨fun h => .inr ⟨he,h⟩,fun h => h.elim
    (fun e => e.trans (by linarith [(low_range mid).2])) And.right⟩

theorem switch_near (z : Readings g f)
    (h : Flat I (score (f.signal g) (switch (f.signal g))) r) (hi : I.Nonempty) :
    let σ := f.signal g
    Within I (top I (raw σ (switch σ)) (1/2)) (split (score σ (switch σ)) (low (1/2))) (7*r) := by
  intro σ
  rw [show 7*r = 4*r+3*r by ring]
  refine top_near mid.le ?_ (raw_mass (by norm_num) z h hi)
    (h.split (low_range mid).1.le (low_range mid).2)
  exact fun i j h₀ h₁ => (switched z j).mp (((switched z i).mpr h₁).trans h₀)

end
end Tidal.Percentile
