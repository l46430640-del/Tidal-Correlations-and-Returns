import Tidal.Assembly.FixedLoss

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open Bell (Archive price)
open Spelling (peak)
open scoped ENNReal Classical

variable {δ d C σ c α ρ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {R w : ℕ} {p : ℕ → ℝ}
  {info : ℝ → ℝ}

def keeps (N : Assembly δ d C σ u S) (P : Recorder R p) (w : ℕ) (l : S) (ε : ℝ) :=
  ε ∈ N.changes l ∧ N.Splits l ε ∧
    ∀ z (r : Rider (Data.first d)) (t : Rider (Data.second d))
      (f : Axes (N.west l r)) (g : Axes (N.series l t ε)) i j,
      let X := ((N.model z l).world ε).g
      Online.Timely (observe P ε (f.signal X) (g.signal X) i j) w (N.positions l ε)

/-- The rule sees both full histories, with precision set separately
in each round, and a function of amplitude (constant if undisclosed). -/
def archived (N : Assembly δ d C σ u S) (R w : ℕ) (info : ℝ → ℝ) (ρ : ℝ) :=
  {c : ℝ | ∃ b, ∃ P : Recorder R (price c b), ∀ᵐ l ∂volume.restrict S,
    ∃ hl : l ∈ S, ∀ α > ρ, ∀ᶠ r in 𝓝[>] (0:ℝ), volume (Ioo 0 r ∩
      {ε | N.keeps (P ∘ info) w ⟨l,hl⟩ ε}ᶜ) ≤ ENNReal.ofReal (α*r)}

def lastPair {a : ℕ} (F : Archive R p a) : Tape a (Grid.places R (p a)) :=
  ⟨F.bits,F.lengths,fun i j => if i.val = a then F.numbers (Fin.last a) j else 0⟩

theorem to_archive : N.blind R w ρ ⊆ N.archived R w info ρ := by
  rintro c ⟨b,P,hP⟩
  exact ⟨b,fun _ _ F H => P _ _ (lastPair F) (lastPair H),hP⟩

theorem disclose : N.archived R w info ρ ⊆ N.archived R w id ρ := by
  rintro c ⟨b,P,hP⟩
  exact ⟨b,P ∘ info,hP⟩

theorem FixedLoss.bound (h : N.FixedLoss R w c ρ) (ha : N.Aligned v)
    (hp : 0 < volume S) (hα : 0 < α) (hc : c ∈ N.archived R w info α) : ρ ≤ α := by
  by_contra! hh
  obtain ⟨β,hβ,hβ'⟩ := exists_between hh
  obtain ⟨b,P,hP⟩ := hc
  obtain ⟨r,t⟩ := ha.centers
  have : NeZero (volume.restrict S) :=
    ⟨fun he => hp.ne' (by simpa using congrArg (fun μ : Measure ℝ => μ univ) he)⟩
  obtain ⟨l,⟨hl,hu⟩,_,hd⟩ := (hP.and (h b _ (.of_forall fun _ => le_rfl) (P ∘ info) t)).exists
  obtain ⟨y,h₁,h₂,h₃⟩ := ((hd r).and_eventually ((hu β hβ).and self_mem_nhdsWithin)).exists
  have hy : 0 < y := h₃
  apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos (hα.trans hh) hy) |>.mpr
    (mul_lt_mul_of_pos_right hβ' hy)).not_ge
  refine h₁.trans ((measure_mono ?_).trans h₂)
  rintro ε ⟨he,_,_,ht⟩
  let i : ℕ → Scan.Cut := fun _ => .late
  exact ⟨he,fun hs => ht 0 (Axes.standard _) (Axes.standard _) i i
    (hs.2.2 0 r t (Axes.standard _) (Axes.standard _) i i)⟩

end
end Tidal.Letter.Assembly
