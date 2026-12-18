import Tidal.Solo.Spacing
import Tidal.Solo.Change

open Set Filter Topology Real
namespace Tidal.Solo
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Scale

variable {A σ l a b t u v w c δ : ℝ} {E H : Set ℝ} {f : ℝ → ℝ} {n k : ℕ}

/-- Two comparisons with exactly the same contrast. Only one count
far in the future distinguishes the unperturbed sides. -/
structure Alternative (U : ℝ → ℕ → Bool) (R : ℝ → ℕ → ℕ)
    (a b ε : ℝ) (k n : ℕ) : Prop where
  same : ∃ j > n+2+k, Echo.Trace j 0 (U a) (U b) (R a) (R b)
  later : Echo.firstLength (R a) (R (a+ε)) = n+2
  earlier : Echo.firstLength (R b) (R (b+ε)) = n

def Example (H : Set ℝ) (δ : ℝ) (U : ℝ → ℕ → Bool) (R : ℝ → ℕ → ℕ) (k n : ℕ) :=
  ∃ a ∈ H, ∃ b ∈ H, ∃ ε ∈ H, 0 < a ∧ a < b ∧ 0 < ε ∧ b+ε < δ ∧
    a+ε ∈ H ∧ b+ε ∈ H ∧ Alternative U R a b ε k n

theorem across (h : Supply A σ l E H f) (hn : Streak.side σ n = -1)
    (hR : Room H c (len (f l) n)) (hd : 2*len (f l) n < δ)
    (ha : a ∈ H) (hb : b ∈ H) (ht : t ∈ H) (hp : 0 < a)
    (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (hg : u-v ∈ Ioo c (1/50000)) (hc : 0 < c)
    (hv' : 1/4 < v) (hw' : w ∈ Ioo (1/4-c/1000) (1/4:ℝ))
    (hf : f (l+a) = branch (f l) n u) (hf' : f (l+b) = branch (f l) n v)
    (hf'' : f (l+t) = branch (f l) n w)
    (hu₁ : triple (f (l+a)) n) (hv₁ : triple (f (l+b)) n)
    (hh : Echo.Pulse (n+(common k).length) 0 (f (l+a)) (f (l+b))) :
    Example H δ (fun i => bits (f (l+i))) (fun i => digit (f (l+i))) k n := by
  have hr := len_pos (f l) n
  obtain ⟨he,h₁,h₂⟩ := spacing h hn ha hb hu hv (sub_pos.mp (hc.trans hg.1)) hf hf'
  have he' := (spacing h hn hb ht hv hw (hw'.2.trans hv') hf' hf'').1
  have hu₂ := shift_bound h ht ((hp.trans he).trans he') hw hf''
  have h₃ : c * len (f l) n / 12 < b-a := by
    linarith only [h₁,mul_lt_mul_of_pos_left hg.1 hr]
  have h₄ : b-a < len (f l) n/30000 := by
    linarith only [hr,h₂,mul_lt_mul_of_pos_left hg.2 hr]
  have h₅ : offset (f l) n (f (l+t)) ∈ Ioo (-(b-a)/2) 0 := by
    rw [hf'',offset]
    have hh := ratio (f l) n hw.1.le (by norm_num) hw'.2
    have hx : 1/4-w < c/1000 := by linarith only [hw'.1]
    exact ⟨by linarith only [h₃,hh.2,mul_lt_mul_of_pos_left hx hr,mul_pos hc hr],
      by linarith only [hh.1,mul_pos hr (sub_pos.mpr hw'.2)]⟩
  obtain ⟨ε,hε,hq,hε',ha',hb',hu',hv'⟩ := bracket h hn ht hp he' hu₂ h₄ h₅ hR h₃
  have hx (i) (hi : i ∈ H) := (h.chart.2.2 _ (h.allowed i hi)).1
  refine ⟨a,ha,b,hb,ε,hε,hp,he,hq,hε'.trans hd,ha',hb',⟨_,?_,hh⟩,?_,?_⟩
  · rw [count]; omega
  · exact three (hx a ha) (hx _ ha') (common_prefix (hx a ha) hu hf).1 hu₁
      (by rw [abs_of_pos hu'.1]; exact hu'.2) hu'.1
  exact one (hx b hb) (hx _ hb') (common_prefix (hx b hb) hv hf').1 hv₁
    (by rw [abs_of_neg hv'.2]; linarith only [hv'.1]) hv'.2

end
end Tidal.Solo
