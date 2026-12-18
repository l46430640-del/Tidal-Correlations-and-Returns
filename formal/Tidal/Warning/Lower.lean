import Tidal.Warning.Triple

open Set Filter Topology Real MeasureTheory
namespace Tidal.Warning
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Cluster
variable {S E : Set ℝ} {D : ℝ → Set ℝ} {f : ℝ → ℝ}
  {K V σ u b t ρ : ℝ} {R w s : ℕ} {v : ℕ → Bool}

/-- Two nested phase tests on the same three bases. One counts a
single unavoidable error, the other a second one. -/
theorem lower (hf : Fiber S f K) (hc : Scale.Calibrated V σ S f)
    (hm : MeasurableSet S) (hb : ∀ l ∈ S, Base (f l)) (hs : 0 < s) (hend : v (s-1) = true)
    (he : E ⊆ S) (hp : 0 < volume E)
    (hD : ∀ l ∈ E, RightFull (D l)) (hS : ∀ l ∈ E, ∀ ε ∈ D l, l+ε ∈ S)
    (hgap : ∀ l ∈ E, ∀ ε ∈ D l, First (differs (f l) (f (l+ε))) (gap (f l) (f (l+ε))))
    (hu : u ≤ 2*((w:ℝ)+Spelling.tally v s+1)) (b : ℝ) (hR : 1 < R)
    (hρ : ρ < area v s) (ht : 0 < t) :
    ∃ a : ℕ, ∃ x, Base x ∧ ∃ U ∈ Ioo (0:ℝ) t, ∃ J : Bool → Set ℝ,
      ENNReal.ofReal (3*ρ*U) ≤ volume (J false) + volume (J true) ∧
      ∃ l : Fin 3 → ℝ, (∀ j, l j ∈ E) ∧ ∀ e, ∀ ε ∈ J e, ε ∈ Ioo 0 U ∧
        2*log (m ε) ≤ a ∧ (∀ j, ε ∈ D (l j)) ∧ ∃ g : Fin 3 → ℕ, Separated e g ∧
        ∀ j, Cluster.Option R (budget u b ε) ε x (f (l 0+ε)) (f (l j)) (f (l j+ε))
          a (a+w) (g j) := by
  have hsize := ((share_limit v s false).add (share_limit v s true)).eventually
    (lt_mem_nhds hρ)
  obtain ⟨d,hρ',hd⟩ := (hsize.and
    (show ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioc (0:ℝ) (1/200000) from Ioc_mem_nhdsGT (by norm_num))).exists
  let H := {l ∈ E | ∃ c ≥ (1:ℝ), ∃ B, RightFull B ∧ Scale.Similar f l c d B}
  have hH : 0 < volume H := by
    refine hp.trans_le (measure_mono_ae ?_)
    filter_upwards [(ae_restrict_iff' hm).mp (hc.similar hm hd.1)] with l hl h
    exact ⟨h,hl (he h)⟩
  have hsub : H ⊆ E := fun _ h => h.1
  choose! c hcl B hB hsim using show ∀ l ∈ H, ∃ c ≥ (1:ℝ), ∃ B, RightFull B ∧
    Scale.Similar f l c d B from fun _ h => h.2
  let D' l := D l ∩ B l
  have hd' (l) (h : l ∈ H) : RightFull (D' l) := Streak.full_inter (hD l h.1) (hB l h)
  obtain ⟨M,a,x,hx,hg,hσ,h,hr,hw,l,hl,hsup,ha,hab,hsm,hf⟩ :=
    stage hf hc hb hs hend hd (hsub.trans he) hH hd'
      (fun l h ε hε => hS l h.1 ε hε.1) hu b hR ht
  let k := w+Spelling.tally v s
  let J e := partners (grid R k M) (target k M) (safe v s e d) (l 0) a (a+w) f (D' ∘ l)
  have hc' := hcl _ (hl 0)
  have hsim' : Scale.Similar f (l 0) (c (l 0)) d (D' (l 0)) :=
    (hsim _ (hl 0)).subset inter_subset_right
  have hn : a+w < a+w+(s+1) := by omega
  have hh := (ha 0).1.mono hn.le
  have hh' := (ha 0).1.mono h.le
  let U := span (f (l 0)) (a+w) (c (l 0))
  have hU := span_mem (x := f (l 0)) hc' (a+w)
  refine ⟨a,x,hx,U,⟨hU.1,hU.2.trans_lt (by rw [← same_mesh hh]; exact hg)⟩,J,?_,
    l,fun j => (hl j).1,?_⟩
  · have hi (e) : ENNReal.ofReal (3*share v s e d*U) ≤ volume (J e) :=
      partner_size (D := D' ∘ l) hd.1 hσ (hsup 0) hc' hsim' (hr.move hh') (Nat.le_add_right ..)
        (by rw [← same_mesh hh',← same_mesh hh]; exact h.scale hn)
        (by rw [← same_mesh hh]; exact hab) hf (hsm 0)
    refine le_trans ?_ (add_le_add (hi false) (hi true))
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    rw [← add_mul,← mul_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ'.le (by norm_num)) hU.1.le
  intro e ε hε
  obtain ⟨h₁,h₂,h₃,h₄⟩ := triple hR hc hb (D := D' ∘ l) hsup hx ha h hr hd.1 hsm hσ
    hc' hsim' hw hε (fun j => hgap _ (hl j).1 _ (hε.2.1 j).1)
  exact ⟨h₁,h₂,fun j => (h₃ j).1,h₄⟩

end
end Tidal.Warning
