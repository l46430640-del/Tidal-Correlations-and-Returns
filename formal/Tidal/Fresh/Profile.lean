import Tidal.Fresh.Slip

open Set Filter Topology Real
namespace Tidal.Fresh
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)
open Streak (Near)

open Subsequence (Fits fits_indices)
open Letter
variable {u v : ℕ → Bool} {n k p g w b : ℕ} {f h : ℕ → ℕ} {B δ C : ℝ}

def width (p w : ℕ) : ℝ := (min p w : ℕ)/ (w:ℝ)

def high (p w : ℕ) : ℝ := (1+width p w)/2

def low (p w : ℕ) : ℝ := (1-width p w)/2

/-- Exact asymptotic endpoints and all intermediate fractions, including
the cost of attaining them. The parameters p and w count alternating
oppositions and observed pairs respectively. -/
structure Profile (u v : ℕ → Bool) (p w : ℕ) (η ε : ℝ) : Prop where
  raw : |Scan.fraction u v w - high p w| ≤ ε
  best : ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ η*w →
    |Scan.best u v w d - low p w| ≤ ε
  outer : ∀ d : ℕ, (d:ℝ) ≤ η*w → ∀ z ∈ Scan.attainable u v w d,
    |z-1/2| ≤ width p w/2+ε
  inner : ∀ x : ℝ, |x-1/2| ≤ width p w/2 →
    ∃ z ∈ Scan.attainable u v w 1, |z-x| ≤ ε

theorem band (hw : 0 < w) (x r : ℝ) :
    |x-1/2| ≤ width p w/2+r ↔ |x*w-w/2| ≤ (min p w:ℕ)/2+r*w := by
  have hw' : (0:ℝ) < w := by positivity
  have he : |x*w-w/2| = |x-1/2| * w := by
    rw [show x*w-w/2 = (x-1/2)*w by ring,abs_mul,abs_of_pos hw']
  rw [← mul_le_mul_iff_left₀ hw',he,width,add_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ hw'.ne']

theorem scaled (hw : 0 < w) {x y r : ℝ} :
    |x*w-y*w| ≤ r*w ↔ |x-y| ≤ r := by
  have hw' : (0:ℝ) < w := by positivity
  rw [← sub_mul,abs_mul,abs_of_pos hw',mul_le_mul_iff_left₀ hw']

variable {η ε : ℝ}

theorem Opening.profile (ho : Opening u v p δ B C) (hw : 0 < w)
    (hη : 0 < η) (he : δ*w+B+(C+1)*(η*w)+2 ≤ ε*w) :
    Profile u v p w η ε := by
  have hc := ho.cost
  have hw' : (0:ℝ) < w := by positivity
  have hp : 0 ≤ (C+1)*(η*w) := by positivity
  constructor
  · rw [← scaled hw,readout,high,width]
    rw [div_mul_eq_mul_div,add_mul,div_mul_cancel₀ _ hw'.ne',one_mul]
    exact (ho.ordinary w).trans (by linarith only [he,hp])
  · intro d hd h
    have hc' := mul_le_mul_of_nonneg_left h (show 0 ≤ C+1 by positivity)
    rw [← scaled hw,low,width]
    rw [div_mul_eq_mul_div,sub_mul,div_mul_cancel₀ _ hw'.ne',one_mul]
    exact (ho.best hd w).trans (by linarith only [he,hc'])
  · intro d h z hz
    rw [band hw]
    have hc' := mul_le_mul_of_nonneg_left h (show 0 ≤ C+1 by positivity)
    refine (ho.bound hz).trans ?_
    linarith only [he,hc',Nat.cast_nonneg (α := ℝ) d]
  intro x hx
  have hx' := (band (p := p) hw x 0).mp (by rwa [add_zero])
  rw [zero_mul,add_zero] at hx'
  obtain ⟨z,hz,ht⟩ := ho.fill hx'
  exact ⟨z,hz,(scaled hw).mp (ht.trans (by linarith only [he,hp]))⟩

theorem Balance.recenter (ha : Balance (endOf u n) (endOf v n) δ B C)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/4) (hb : 0 ≤ B) (hc : 0 ≤ C)
    {K : ℝ} (hk : |(g:ℝ)-n| ≤ K) :
    Opening (endOf u g) (endOf v g) 0 δ (B+K) C := by
  rw [abs_le] at hk
  have hh : 0 ≤ K := by linarith
  refine ⟨hd,by positivity,hc,by simp,by simp,?_⟩
  rw [identity,identity]
  rcases le_total n g with hn|hn
  · have ht := ha.skip (g-n)
    rw [plus,plus,Nat.add_sub_of_le hn] at ht
    apply ht.mono
    have h := mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) (g-n))
    rw [Nat.cast_sub hn] at h ⊢
    linarith
  have ht : Balance (endOf (endOf u g) (n-g)) (endOf (endOf v g) (n-g)) δ B C := by
    rw [plus,plus,Nat.add_sub_of_le hn]
    exact ha
  apply (ht.prepend hd hb hc).mono
  rw [Nat.cast_sub hn]
  linarith

theorem calm_start (ha : Calm (endOf u (n+3)) (endOf v (n+3)) b δ C)
    (hd : 0 ≤ δ) (hc : 0 ≤ C) :
    Balance (endOf u n) (endOf v n) δ (δ*b+2) C := by
  have ht : Balance (endOf (endOf u n) 3) (endOf (endOf v n) 3) δ (δ*b) C := by
    rw [plus,plus]
    intro w k f h hf hh
    rw [← mul_add]
    exact ha _ _ _ _ hf hh
  apply (ht.prepend hd (by positivity) hc).mono
  norm_num

/-- The two clocks give different answers on short windows. -/
structure Transition (u v : ℕ → Bool) (g n a b : ℕ) (η ε : ℝ) : Prop where
  first : First (fun i => u i ≠ v i) g
  lag : (g:ℝ)-n ≤ ε*b
  bit : ∀ w ≥ b, Profile (endOf u g) (endOf v g) (n-g) w η ε
  length : ∀ w ≥ b, Profile (endOf u n) (endOf v n) 0 w η ε
  alarm : ∀ w ≥ b, Profile (endOf u a) (endOf v a) 0 w η ε

theorem transition {s t : ℕ → ℕ} {a : ℕ} {K : ℝ}
    (ha : Calm (endOf u (n+3)) (endOf v (n+3)) b δ C)
    (hf : First (fun i => u i ≠ v i) g) (hr : Streak.Run u v s t g n)
    (hδ : 0 < δ) (hd : δ ≤ 1/4) (he : 8*δ ≤ ε) (hc : 0 ≤ C)
    (hk : |(a:ℝ)-n| ≤ K) (hb : K+8 ≤ δ*b) :
    Transition u v g n a b (δ/(C+1)) ε := by
  have hK := (abs_nonneg _).trans hk
  have hm := calm_start ha hδ.le hc
  obtain ⟨hg,hg'⟩ := opening hm hδ.le hd (by positivity) hc hf hr
  have h (u v : ℕ → Bool) (p : ℕ) (B : ℝ) (ho : Opening u v p δ B C) (hB : B ≤ 5*(δ*b))
      (w : ℕ) (hw : b ≤ w) : Profile u v p w (δ/(C+1)) ε := by
    have hl : 0 < b := Nat.pos_of_ne_zero (by intro hh; rw [hh,Nat.cast_zero,mul_zero] at hb; linarith)
    apply ho.profile (hl.trans_le hw) (by positivity)
    rw [← mul_assoc (C+1),mul_div_cancel₀ _ (by positivity)]
    linarith only [hB,hb,hK,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw) hδ.le,
      mul_le_mul_of_nonneg_right he (Nat.cast_nonneg w)]
  refine ⟨hf,?_,h _ _ _ _ hg' (by linarith),?_,?_⟩
  · linarith only [hg,hb,hK,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg b)]
  · exact h _ _ _ _ (hm.recenter hδ.le hd (by positivity) hc
      (show |(n:ℝ)-n| ≤ K by simpa)) (by linarith)
  exact h _ _ _ _ (hm.recenter hδ.le hd (by positivity) hc hk) (by linarith)

end
end Tidal.Fresh
