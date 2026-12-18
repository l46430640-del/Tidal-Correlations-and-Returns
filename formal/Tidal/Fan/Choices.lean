import Tidal.Fan.Stop
import Tidal.Streak.Edge

open Set Filter Topology Real
namespace Tidal.Fan
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)
open Streak (Near Sign side)

variable {E D : Set ℝ} {f : ℝ → ℝ} {l : ℝ}

theorem shrink (x : ℝ) : Tendsto (len x) atTop (𝓝[>] 0) := by
  have ht := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (Resolution.denom_top x)
  exact tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun _ => (len_pos ..).le)
    (fun _ => (len_bounds ..).2) (ht.const_div_atTop 1), .of_forall fun _ => len_pos ..⟩

def Choices (E : Set ℝ) (l : ℝ) (u : ℕ → Bool) (r : ℕ → ℕ)
    (v : E → ℕ → Bool) (t : E → ℕ → ℕ) :=
  ∀ D, RightFull D → ∀ B : ℝ, ∀ δ > 0, ∃ᶠ g in atTop,
    ∀ p : ℕ, Streak.rate*p ≤ Streak.edge 1 g+B →
      ∃ ε ∈ D, ε ∈ Ioo (0:ℝ) δ ∧ ∃ h : l+ε ∈ E,
        Delay u (v ⟨_,h⟩) r (t ⟨_,h⟩) g (g+p)

theorem choices (h : Echo.Uniform E f) (he : MeasurableSet E) (hf : Measurable f) :
    ∀ᵐ l ∂volume.restrict E, Choices E l (bits (f l)) (digit (f l))
      (fun z => bits (f z)) (fun z => digit (f z)) := by
  obtain ⟨_,hw⟩ := Resolution.fiber h he hf
  obtain ⟨L,hL,hc⟩ := Streak.comparison h
  have hb := hw.pull base_ae
  have ht := right_fibres (P := fun _ z => Base (f z)) he (Eventually.of_forall fun _ => hb)
  filter_upwards [ht,hb,Streak.sharp h he hf] with l hl hx ha D hd B δ hδ
  obtain ⟨hl,A,_,_,hA,hy⟩ := hl
  let H := D ∩ A
  have hm : RightFull H := Streak.full_inter hd hA
  obtain ⟨σ,hs,ho,R,hR,hr⟩ := reach h hl hm (fun _ hε => (hy _ hε.2).1)
  have hz (ε) (hε : ε ∈ H) : Base (f (l+ε)) := (hy _ hε.2).2
  obtain ⟨d,hd',hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ho
  have hu := ha.lower H hm B d hd'
  have hv := (shrink (f l)).eventually (hr.and
    ((eventually_lt_nhds (div_pos hδ hR)).filter_mono nhdsWithin_le_nhds))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hv
  apply (hu.and_eventually (eventually_ge_atTop N)).mono
  rintro g ⟨⟨ε,hε,hε',hy',hr'⟩,hg⟩ p hp
  let y := f (l+ε)
  let n := splitAt (f l) y
  have hn := (hc _ hl ε hε'.1 hy').spec.1
  have h₁ : Streak.edge 1 g+B < Streak.rate*(n-(g:ℝ)) := hr'.lead.2.1
  have h₂ : g+p < n := by
    have h₃ := lt_of_mul_lt_mul_left (hp.trans_lt h₁) Streak.rate_pos.le
    exact_mod_cast (show (g:ℝ)+p < n by linarith)
  have h₄ : Streak.Run (bits (f l)) (bits y) (digit (f l)) (digit y) g n := hr'.run
  have h₅ : g ≤ g+p := Nat.le_add_right ..
  obtain ⟨hv,hb⟩ := hN _ (hg.trans h₅)
  obtain ⟨t,ht,ht',hp⟩ := stop hx (hz _ hε) hz hv hs (hh hε' hy') (hn.mono h₂.le)
    hr'.first h₅ (h₄.1 _ ⟨h₅,h₂.le⟩) (h₄.2 _ ⟨h₅,h₂⟩).1
  exact ⟨t,ht.1,⟨ht'.1,ht'.2.trans ((lt_div_iff₀' hR).mp hb)⟩,(hy _ ht.2).1,hp⟩

end
end Tidal.Fan
