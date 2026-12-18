import Tidal.Warning.Lower
import Tidal.Warning.Count
import Tidal.Assembly.EveryLaunch

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Cluster (budget)
open Spelling (alternating)

variable {δ d C σ c α β : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {j w R : ℕ}

def TripleLoss (N : Assembly δ d C σ u S) :=
  ∀ (P : Rule) (R : ℕ), 1 < R → ∀ w j : ℕ, 0 < j → ∀ c ≤ 2*((w:ℝ)+j+1), ∀ b : ℝ,
    ∀ D : ℝ → Set ℝ, (∀ l ∈ S, RightFull (D l)) → ∀ ρ < Warning.error j,
    ∀ᵐ l ∂volume.restrict S, ∃ᶠ r in 𝓝[>] (0:ℝ),
      ENNReal.ofReal (ρ*r) ≤ volume (Ioo 0 r ∩ N.failures P R w 0 c b D l)

/-- An extra error is compulsory on the part of the opposite cylinder
where all three dates differ. This also applies to randomized answers. -/
theorem Aligned.tripleLoss (h : N.Aligned v) (hc : N.Precision)
    (hm : MeasurableSet S) (hs : S ⊆ Selection.selected C σ u)
    (hf : Selection.Family C σ u) : N.TripleLoss := by
  intro P R hR w j hj c hv b D hD ρ hρ
  have hb (l) (hl : l ∈ S) : Base (Selection.record u l) :=
    (N.model 0 ⟨l,hl⟩).selection.law.base
  refine Warning.frequent hm ρ _ ?_
  intro E he hp t ht
  obtain ⟨V,hV,hT⟩ := h.test_steps hc he (fun l hl => hD l (he hl)) 0 one_pos
  have hS (l) (hl : l ∈ E) (ε) (hε : ε ∈ V l) : l+ε ∈ S := by
    let a : S := ⟨l,he hl⟩
    exact N.rate_mem (hT a ε hε).2.1 ▸ (N.rate a ε).2
  have hh (l) (hl : l ∈ E) (ε) (hε : ε ∈ V l) :
      First (differs (Selection.record u l) (Selection.record u (l+ε)))
        (gap (Selection.record u l) (Selection.record u (l+ε))) := by
    let a : S := ⟨l,he hl⟩
    obtain ⟨_,he,hr⟩ := hT a ε hε
    rw [← show (N.rate a ε).val = l+ε from N.rate_mem he]
    exact hr.bits
  have hend : alternating (2*j-1-1) = true := by simp only [alternating,decide_eq_true_eq]; omega
  obtain ⟨n,x,hx,U,hU,J,hJ,l,hl,hh⟩ :=
    Warning.lower (Watch.restrict hf.fiber hs hm) hc.chart hm hb (by omega : 0 < 2*j-1)
      hend he hp hV hS hh (w := w) (by rwa [Spelling.odd_tally] : c ≤ _) b hR hρ ht
  let a (i) : S := ⟨l i,he (hl i)⟩
  refine ⟨U,hU,J,hJ,l,hl,?_⟩
  intro e ε hε
  obtain ⟨hi,ha,hV',g,hg,hopt⟩ := hh e ε hε
  have ht' (i) := hT (a i) ε (hV' i)
  let y := Selection.record u (N.rate (a 0) ε)
  let Z := budget c b ε
  let p := P ε n _ (Tape.target R n ε Z x) (Tape.target R n ε Z y)
  have hu (i) (hi : p.hits (g i) 0 ≤ 1/2) : ε ∈ N.failures P R w 0 c b D (l i) := by
    have H : N.Candidate R 0 1 ε Z x y (a i) n (n+w) (g i) := by
      refine h.candidate (ht' i).2.1 hx.typical.1
        (hb _ (N.rate (a 0) ε).2).typical.1 ha (ht' i).2.2 ?_
      unfold y
      rw [N.rate_mem (ht' i).2.1,N.rate_mem (ht' 0).2.1]
      exact hopt i
    exact ⟨(ht' i).1,(a i).2,H.step,H.uncertain P hi⟩
  refine ⟨hi,g,hg,fun i k hik => ?_⟩
  have hb := p.bounded {g i,g k}
  rw [Finset.sum_insert (by simpa using hik),Finset.sum_singleton] at hb
  apply Or.imp (hu i) (hu k)
  simp only [Guess.hits,Nat.sub_zero,add_zero,Finset.Icc_self,Finset.sum_singleton]
  by_contra! hn
  linarith only [hb,hn.1,hn.2]

theorem TripleLoss.forced (h : N.TripleLoss) (hm : MeasurableSet S)
    (hR : 1 < R) (hj : 0 < j) (hc : c ≤ 2*((w:ℝ)+j+1)) (hα : α < Warning.error j) :
    N.Forced R w c α := by
  intro b P D hd
  filter_upwards [ae_restrict_mem hm,h (Online.guess P) R hR w j hj c hc b D
    (fun _ _ => hd _) α hα] with l hl hh
  refine ⟨hl,hh.mono fun r hr => hr.trans (measure_mono ?_)⟩
  rintro ε ⟨he,ha,_,ht,hs,hq⟩
  refine ⟨⟨he,ha⟩,ht,hs,?_⟩
  intro z r t f g i j _ hv
  have ho := hq z r t f g i j
  dsimp only at ho
  rw [hv.guess] at ho
  norm_num at ho

theorem Forced.excludes (h : N.Forced R w c β) (hN : N.Aligned v)
    (hp : 0 < volume S) (ha : α ∈ Ioo (0:ℝ) β) : c ∉ N.feasible R w α := by
  rintro ⟨b,P,hP⟩
  have : NeZero (volume.restrict S) :=
    ⟨fun he => hp.ne' (by simpa using congrArg (fun μ : Measure ℝ => μ univ) he)⟩
  obtain ⟨l,⟨_,hu⟩,_,hd⟩ := (hP.and (h b P (fun _ => univ) (by simp [RightFull]))).exists
  obtain ⟨γ,hγ,hγ'⟩ := exists_between ha.2
  obtain ⟨r,hr,hb,hr'⟩ := (hd.and_eventually ((hu γ hγ).and self_mem_nhdsWithin)).exists
  have hx : 0 < r := hr'
  apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos (ha.1.trans ha.2) hx) |>.mpr
    (mul_lt_mul_of_pos_right hγ' hx)).not_ge
  refine hr.trans ((measure_mono ?_).trans hb)
  rintro ε ⟨⟨hε,_⟩,_,_,ht⟩
  obtain ⟨r,t⟩ := hN.centers
  exact ⟨hε,fun hs => ht 0 r t (Axes.standard _) (Axes.standard _) (fun _ => .late)
    (fun _ => .late) (hs.2.2 0 r t _ _ _ _)⟩

theorem Aligned.lower_price (h : N.Aligned v) (hl : N.TripleLoss)
    (hm : MeasurableSet S) (hp : 0 < volume S) (hR : 1 < R) (hj : 0 < j)
    (ha : α ∈ Ioo (0:ℝ) (Warning.error j)) (hc : c ∈ N.feasible R w α) :
    2*((w:ℝ)+j+1) < c := by
  by_contra! hv
  obtain ⟨β,hβ,hβ'⟩ := exists_between ha.2
  exact (hl.forced hm hR hj hv hβ').excludes h hp ⟨ha.1,hβ⟩ hc

end
end Tidal.Letter.Assembly
