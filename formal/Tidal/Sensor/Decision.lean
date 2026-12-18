import Tidal.Sensor.Images

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical Matrix

open Sensor Crossover
variable {δ d C σ l c η : ℝ} {u : Flux.Base} {D : Set ℝ}

namespace Sensor

/-- Search starts at the current test. The returned index is the
number of agreeing bits before the first disagreement. -/
def Predicts (x y : ℝ) (a : ℕ) (P Q ρ : ℝ) :=
  ∀ r s : ℝ, |r-P| ≤ ρ → |s-Q| ≤ ρ →
    ∃ j, First (differs r s) j ∧ First (differs x y) (a+j)

theorem Predicts.index {x y A C P Q ρ r s : ℝ} {a : ℕ}
    (h : Predicts x y a P Q ρ) (b : Logbook A C x) (e : Logbook A C y)
    (hr : |r-P| ≤ ρ) (hs : |s-Q| ≤ ρ) :
    First (differs r s) (gap r s) ∧ first b e = a+gap r s := by
  obtain ⟨j,hj,he⟩ := h r s hr hs
  rw [Letter.first_eq,Crossover.gap,Crossover.gap,Crossover.first_eq hj,Crossover.first_eq he]
  exact ⟨hj,rfl⟩

end Sensor

namespace Family

/-- One scalar pair is compatible with both the perturbed and
unperturbed measurements. Only the scalar reports are compared. -/
def Overlap (p : Family δ d C σ l c u D) (η B : ℝ) (a : ℕ) (P Q ρ : ℝ) :=
  ∃ w : ℝ, |w-P| ≤ ρ ∧ |w-Q| ≤ ρ ∧
    ∀ R S, p.Images η B 0 a R S → |w-R| ≤ ρ ∧ |w-S| ≤ ρ

theorem tolerance (p : Family δ d C σ l c u D) (hη : 0 < η) (B : ℝ) :
    ∃ K > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ a : ℕ, 2*log (m ε) ≤ a →
      a ≤ depth (Selection.record u l) ε → ∀ P Q, p.Images η B ε a P Q →
        let x := Selection.record u l
        let y := phases u l D ε
        let t := Watch.time x a
        |t-log |P-Q|-m ε| ≤ K ∧
        (∀ M, m ε+K*log (m ε) ≤ t+M → Predicts x y a P Q (exp (-M))) ∧
        ∀ M, t+M ≤ m ε-K → p.Overlap η B a P Q (exp (-M)) := by
  have h := p.selection.law
  obtain ⟨L,hL,hs⟩ := p.scales
  obtain ⟨K,hK,hb⟩ := h.toShared.balance hL hs
  obtain ⟨_,_,hf⟩ := h.locate
  refine ⟨K,hK,?_⟩
  filter_upwards [self_mem_nhdsWithin,hb,hf,
    (p.sampled hη B).filter_mono (nhdsWithin_mono _ h.positive)]
    with ε he hu hi hv a ha hd P Q hq
  obtain ⟨hp,hr⟩ := hv a ha _ (.inr he) P Q hq
  have ht := hu a hd P Q hp hr
  refine ⟨?_,?_,?_⟩
  · obtain ⟨h₁,h₂⟩ := ht.signal
    have hh := (exp_pos _).trans_le h₁
    rw [← le_log_iff_exp_le hh] at h₁
    rw [← log_le_iff_le_exp hh] at h₂
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂]
  · intro M hm r s hr hs
    refine ⟨_,ht.recover _ hm r s hr hs,?_⟩
    rw [Nat.add_sub_of_le ht.before]
    exact hi.2
  intro M hm
  obtain ⟨w,hw,hx,hy⟩ := ht.common _ hm
  refine ⟨w,hw,hx,fun R S h₀ => ?_⟩
  obtain ⟨h₁,h₂⟩ := hv a ha _ (.inl rfl) R S h₀
  rw [h.zero] at h₂
  exact ⟨hy _ h₁,hy _ h₂⟩

end Family

end
end Tidal.Letter
