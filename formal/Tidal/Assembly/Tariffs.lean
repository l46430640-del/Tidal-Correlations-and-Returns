import Tidal.Assembly.Retention
import Tidal.Assembly.ComparisonBounds

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open Spelling (peak)

variable {δ d C σ c α : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {R w k : ℕ} {info : ℝ → ℝ}

def archiveCost (N : Assembly δ d C σ u S) (R w : ℕ) (info : ℝ → ℝ) (α : ℝ) :=
  sInf (N.archived R w info α)

def archiveError (N : Assembly δ d C σ u S) (R w : ℕ) (info : ℝ → ℝ) (c : ℝ) :=
  sInf {α : ℝ | 0 < α ∧ c ∈ N.archived R w info α}

theorem Recorded.strict (hr : N.Recorded) (h : N.Aligned v) (hp : 0 < volume S)
    (hR : 1 < R) (hα : α ∈ Ioo (0:ℝ) (1/2)) (hc : c ∈ N.archived R w info α) :
    2*((w:ℝ)+1) < c := by
  by_contra! he
  obtain ⟨β,hβ,hβ'⟩ := exists_between hα.2
  exact hβ.not_ge (((hr R hR w c).1 he β ⟨hα.1.trans hβ,hβ'⟩).bound h hp hα.1 hc)

/-- Keep every display from round zero. Revealing the amplitude,
partial disclosure and no disclosure all obey the same bounds. -/
def Storage (N : Assembly δ d C σ u S) :=
  ∀ R : ℕ, 1 < R → ∀ (w : ℕ) (info : ℝ → ℝ),
    (∀ α ∈ Ioo (0:ℝ) (1/2),
      max 2 (2*(log (1/α)/Spelling.rate)-1.51) ≤ N.archiveCost R w id α-2*w ∧
      (∀ j : ℕ, α < 249/500*peak j → 2*((w:ℝ)+j+1) ≤ N.archiveCost R w id α) ∧
      N.archiveCost R w id α ≤ N.archiveCost R w info α ∧
      N.archiveCost R w info α ≤ N.blindCost R w α ∧
      ∀ k : ℕ, 6/5*peak k ≤ α → N.blindCost R w α ≤ 2*((w:ℝ)+k)) ∧
    ∀ k : ℕ, 0 < k → ∀ c ∈ Ioc (2*((w:ℝ)+k)) (2*((w:ℝ)+k+1)),
      249/500*peak k ≤ N.archiveError R w id c ∧
      N.archiveError R w id c ≤ N.archiveError R w info c ∧
      N.archiveError R w info c ≤ N.blindError R w c ∧ N.blindError R w c ≤ 6/5*peak k

theorem Aligned.storage (h : N.Aligned v) (hr : N.Recorded) (ha : N.ComparisonBounds)
    (hu : N.Autonomous) (hp : 0 < volume S) : N.Storage := by
  intro R hR w info
  constructor
  · intro α hα
    obtain ⟨k,hk,_⟩ := sufficient_count hα
    have he := (ha R hR w).1 α hα
    have hx := (he k hk).1.mono to_blind
    have hy : (N.archived R w info α).Nonempty := hx.mono to_archive
    have hz := hy.mono disclose
    have hb : ∀ c ∈ N.archived R w id α, 2*((w:ℝ)+1) ≤ c :=
      fun _ hc => (hr.strict h hp hR hα hc).le
    have hd : BddBelow (N.archived R w id α) := ⟨_,hb⟩
    have hj : ∀ j : ℕ, α < 249/500*peak j → 2*((w:ℝ)+j+1) ≤ N.archiveCost R w id α := by
      intro j hα'
      refine le_csInf hz fun c hc => ?_
      by_contra! hc'
      exact hα'.not_ge (((hr R hR w c).2 j hc'.le).bound h hp hα.1 hc)
    refine ⟨lower_charge hα ?_ hj,hj,csInf_le_csInf hd hy disclose,
      csInf_le_csInf (hd.mono disclose) hx to_archive,fun j hj => ?_⟩
    · linarith only [show 2*((w:ℝ)+1) ≤ N.archiveCost R w id α from le_csInf hz hb]
    exact (he j hj).2.2.1.trans (he j hj).2.2.2
  intro k hk c hc
  let H (F : ℝ → Set ℝ) := {α : ℝ | 0 < α ∧ c ∈ F α}
  have hx : (H (N.blind R w)).Nonempty :=
    ⟨_,mul_pos (by norm_num) (Spelling.peak_pos k),to_blind (h.independent hu hR hk le_rfl hc.1)⟩
  have hi : H (N.blind R w) ⊆ H (N.archived R w info) :=
    fun _ hh => ⟨hh.1,to_archive hh.2⟩
  have hj : H (N.archived R w info) ⊆ H (N.archived R w id) :=
    fun _ hh => ⟨hh.1,disclose hh.2⟩
  have hb (F) : BddBelow (H F) := ⟨0,fun _ hh => hh.1.le⟩
  have hd := (ha R hR w).2 k hk _ hc
  refine ⟨le_csInf ((hx.mono hi).mono hj) fun _ hh => ?_,
    csInf_le_csInf (hb _) (hx.mono hi) hj,csInf_le_csInf (hb _) hx hi,hd.2.1.trans hd.2.2⟩
  exact ((hr R hR w c).2 k hc.2).bound h hp hh.1 hh.2

theorem Storage.uniform (h : N.Storage) (hR : 1 < R) (hα : α ∈ Ioo (0:ℝ) (1/2))
    (info : ℝ → ℝ) :
    N.archiveCost R w info α-2*w-2*(log (1/α)/Spelling.rate) ∈ Icc (-1.51:ℝ) 2.7 := by
  obtain ⟨k,hk,hu⟩ := sufficient_count hα
  obtain ⟨ha,_,hb,hd,he⟩ := (h R hR w info).1 α hα
  constructor <;> linarith only [(max_le_iff.mp ha).2,hb,hd,he k hk,hu]

theorem Storage.percent (h : N.Storage) (hR : 1 < R) (w : ℕ) (info : ℝ → ℝ) :
    N.archiveCost R w info (1/100) ∈ Icc (2*w+10:ℝ) (2*w+12) := by
  obtain ⟨_,ha,hb,hd,he⟩ := (h R hR w info).1 (1/100) (by constructor <;> norm_num)
  have hl := ha 4 fourth
  have hu := he 6 sixth.le
  norm_num at hl hu
  constructor <;> linarith only [hl,hb,hd,hu]

theorem Storage.measured (h : N.Storage) {b : ℕ → Bool} (hb : FromBits b)
    (hR : 1 < R) (hk : 0 < k) (hc : c ∈ Ioc (2*((w:ℝ)+k)) (2*((w:ℝ)+k+1)))
    (info : ℝ → ℝ) :
    ∃ F > (0:ℝ), Tendsto (Spelling.sample b k) atTop (𝓝 F) ∧
      2/5*F ≤ N.archiveError R w id c ∧ N.archiveError R w id c ≤ N.archiveError R w info c ∧
      N.archiveError R w info c ≤ N.blindError R w c ∧ N.blindError R w c ≤ 11/10*F := by
  obtain ⟨ha,hm,hn,hu⟩ := (h R hR w info).2 k hk _ hc
  have hf := Spelling.density hk
  refine ⟨_,Spelling.stationary_pos k,hb.1.1 k,?_,hm,hn,?_⟩
  · linarith only [hf.2,ha,Spelling.peak_pos k]
  linarith only [hu,hf.1,Spelling.peak_pos k]

end
end Tidal.Letter.Assembly
