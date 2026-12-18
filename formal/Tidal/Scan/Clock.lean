import Tidal.Advance.Alphabet

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open scoped Classical

/-! From the observed scalar alone. Times start at zero. Counting the
events strictly before the present one does not require the lifetime. -/

namespace Scan

inductive Cut
  | early
  | late

def mark (σ : ℝ → ℂ) (c : Cut) (t : ℝ) :=
  (σ t).im = 0 ∧ match c with
  | .early => (σ t).re < -4
  | .late => 1 < (σ t).re

def high (c : Cut) (z : ℂ) : Bool :=
  match c with
  | .early => decide (z.re < -27)
  | .late => decide (27/2 < z.re)

def before (P : ℝ → Prop) (t : ℝ) := {u ∈ Ico 0 t | P u}

def ranked (P : ℝ → Prop) (n : ℕ) :=
  {t | 0 ≤ t ∧ P t ∧ (before P t).Finite ∧ (before P t).ncard = n}

def time (σ : ℝ → ℂ) (c : Cut) (n : ℕ) := sInf (ranked (mark σ c) n)

def word (σ : ℝ → ℂ) (c : ℕ → Cut) (n : ℕ) :=
  high (c n) (σ (time σ (c n) n))

def passages (σ : ℝ → ℂ) (r t : ℝ) :=
  {u ∈ Ioc r t | (σ u).im = 0 ∧ (σ u).re < 0}

def lengths (σ : ℝ → ℂ) (c : ℕ → Cut) (n : ℕ) :=
  (passages σ (time σ (c n) n) (time σ (c (n+1)) (n+1))).ncard

/-- The index of the last mark of a finite prefix is unaffected by
an arbitrary continuation of the signal. -/
theorem countAt {P : ℝ → Prop} {s : ℕ → ℝ} {n : ℕ} (hs : StrictMonoOn s (Iic n))
    (hp : ∀ k ≤ n, 0 ≤ s k)
    (h : ∀ u ∈ Icc 0 (s n), P u ↔ ∃ k ≤ n, u = s k) :
    IsLeast (ranked P n) (s n) := by
  have hn : n ∈ Iic n := mem_Iic.mpr le_rfl
  have hx : before P (s n) = s '' (↑(Finset.range n) : Set ℕ) := by
    ext t
    constructor
    · rintro ⟨⟨ht,ht'⟩,hu⟩
      obtain ⟨k,hk,rfl⟩ := (h t ⟨ht,ht'.le⟩).mp hu
      exact ⟨k,Finset.mem_range.mpr ((hs.lt_iff_lt hk hn).mp ht'),rfl⟩
    rintro ⟨j,hj,rfl⟩
    have hu := Finset.mem_range.mp hj
    have ht := hs hu.le hn hu
    exact ⟨⟨hp _ hu.le,ht⟩,(h _ ⟨hp _ hu.le,ht.le⟩).mpr ⟨_,hu.le,rfl⟩⟩
  have hf : (before P (s n)).Finite := hx.symm ▸ (Finset.finite_toSet _).image _
  have hi := hs.injOn.mono (show (↑(Finset.range n) : Set ℕ) ⊆ Iic n from
    fun _ hz => (Finset.mem_range.mp hz).le)
  have he : (before P (s n)).ncard = n := by
    rw [hx,hi.ncard_image,Set.ncard_coe_finset,Finset.card_range]
  refine ⟨⟨hp _ hn,(h _ ⟨hp _ hn,le_rfl⟩).mpr ⟨n,hn,rfl⟩,hf,he⟩,?_⟩
  rintro t ⟨ht,hu,_,hc⟩
  by_contra! hl
  have hlt : before P t ⊂ before P (s n) :=
    ⟨fun _ hu => ⟨⟨hu.1.1,hu.1.2.trans hl⟩,hu.2⟩,fun ha =>
      lt_irrefl t (ha (show t ∈ before P (s n) from ⟨⟨ht,hl⟩,hu⟩)).1.2⟩
  exact (Set.ncard_lt_ncard hlt hf).ne (hc.trans he.symm)

theorem count {P : ℝ → Prop} {s : ℕ → ℝ} (hs : StrictMono s)
    (hp : ∀ k, 0 ≤ s k) (n : ℕ)
    (h : ∀ u ∈ Icc 0 (s n), P u ↔ ∃ k, u = s k) :
    IsLeast (ranked P n) (s n) := by
  apply countAt (hs.strictMonoOn _) (fun k _ => hp k)
  intro u hu
  rw [h _ hu]
  exact ⟨fun ⟨k,hk⟩ => ⟨k,hs.le_iff_le.mp (hk ▸ hu.2),hk⟩,
    fun ⟨k,_,hk⟩ => ⟨k,hk⟩⟩

end Scan

open Scan

variable {A C x : ℝ} {b : Logbook A C x} {g : Weaver.Metric} {f : Axes b}

namespace Logbook
variable (b)

def stamp (c : Cut) := match c with
  | .early => b.lead
  | .late => b.beat

def windowAt (i : ℕ) := Icc (b.lead i) (b.beat i)

theorem stamp_in (c : Cut) (i : ℕ) : b.stamp c i ∈ b.windowAt i := by
  cases c
  · exact ⟨le_rfl,(b.in_advance i).1.le⟩
  exact ⟨(b.in_advance i).1.le,le_rfl⟩

theorem on_clock {t : ℝ} {i : ℕ} (ht : t ∈ b.windowAt i) : t ∈ b.life :=
  ⟨(b.lead_in i).1.trans ht.1,ht.2.trans_lt (b.beat_in i).2⟩

theorem successive {u : ℕ → ℝ} (hu : ∀ i, u i ∈ b.windowAt i) : StrictMono u := by
  intro i j hij
  exact ((hu i).2.trans_lt (b.in_advance i).2).trans_le
    ((b.pulses_strict.monotone (b.chain.increasing hij)).trans (hu j).1)

theorem stamp_ordered (c : Cut) : StrictMono (b.stamp c) :=
  b.successive (b.stamp_in c)

end Logbook

end
end Tidal.Letter
