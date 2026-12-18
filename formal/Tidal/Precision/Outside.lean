import Tidal.Principal.Rest
import Tidal.Spectrum.Triangle

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Tides Spectral Optics
open scoped Matrix Classical

/-- The pointwise algebraic constraints on a pair of vacuum tides. -/
structure Tide (W : Mat) : Prop where
  sym : Wᵀ = W
  free : Matrix.trace W = 0

variable {W : Mat}

theorem Tide.entries (h : Tide W) : ∃ M : Frame.Sym ℂ, W = Matrix.of M.entry ∧
    M.xx + M.yy + M.bb = 0 := by
  refine ⟨⟨W 0 0,W 0 1,W 0 2,W 1 1,W 1 2,W 2 2⟩,?_,?_⟩
  · have hs : ∀ i j, W j i = W i j := fun i j => congrArg (fun M => M i j) h.sym
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact hs _ _
  simpa [Matrix.trace,Fin.sum_univ_succ,add_assoc] using h.free

theorem Tide.form (h : Tide W) : ∃ A B, special W = Pencil.index A B ∧
    ∀ x, Eigen W x ↔ Root A B x := by
  obtain ⟨M,rfl,ht⟩ := h.entries
  refine ⟨I M,J M,?_,?_⟩
  · rw [special,(invariants M ht).1,(invariants M ht).2,Pencil.index]
    ring
  intro x
  rw [Eigen,characteristic _ ht]
  rfl

def early (W : Mat) := decide ((special W).re < 0)

/-- Off the Kasner interval a real index selects a unique unpaired
modulus. This holds before taking any small-error limit. -/
theorem Tide.simple (h : Tide W) (he : Outside (special W)) :
    Optics.finite W (early W) := by
  obtain ⟨A,B,hs,hr⟩ := h.form
  unfold early
  rw [hs] at he ⊢
  obtain ⟨u,v,w,h⟩ := sorted A B
  obtain ⟨hv,hq,hc⟩ := h.results he
  have hw := (one_lt_div hv).mp hq
  rcases hc with ⟨hp,ha,_⟩|⟨hp,ha,hb,_⟩
  · rw [decide_eq_true hp]
    have hu := hw.trans_eq ha.symm
    have hn : u ≠ w := by
      intro heq
      have hf : v = -(2*w) := by linear_combination h.sum - heq
      rw [hf,norm_neg,norm_mul,Complex.norm_ofNat] at hw
      linarith [norm_nonneg w]
    exact ⟨u,w,v,fun x => (hr x).trans h.toSplit.flip.roots,
      ⟨hn,ne_of_apply_ne norm hu.ne',ne_of_apply_ne norm hw.ne'⟩,neg_lt_neg hu,neg_lt_neg hw⟩
  rw [decide_eq_false (not_lt_of_ge (zero_le_one.trans hp.le))]
  have hu := ha.trans_lt hw
  have hn : u ≠ v := by
    intro heq
    have hf : w = -(2*v) := by linear_combination h.sum - heq
    rw [hf,norm_neg,norm_mul,Complex.norm_ofNat,mul_div_cancel_right₀ _ hv.ne'] at hb
    exact hb.false
  exact ⟨u,v,w,fun x => (hr x).trans h.toSplit.roots,
    ⟨hn,ne_of_apply_ne norm hu.ne,ne_of_apply_ne norm hw.ne⟩,hu,hw⟩

theorem Tide.principal (h : Tide W) (he : Outside (special W)) :
    ∃ u v w, Optics.Star W u v w (early W) ∧
      (∃! a, Principal.PrincipalRest W u v w a) ∧
      ∀ a, Principal.PrincipalRest W u v w a → (result W (early W)).G = a.G^2 := by
  obtain ⟨u,v,w,hs⟩ := h.simple he
  exact ⟨u,v,w,hs,Principal.principal h.sym hs⟩

end
end Tidal.Precision
