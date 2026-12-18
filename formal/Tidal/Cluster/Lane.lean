import Tidal.Cluster.Words
import Tidal.Cluster.Sector
import Tidal.Cluster.Ready
import Tidal.Rival.Edge
import Tidal.Cluster.Target

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

def portion (p : ℝ) (q : ℕ) := p*(7/20:ℝ)^(q+1)/2^30

theorem portion_pos {p : ℝ} (hp : 0 < p) (q : ℕ) : 0 < portion p q := by
  unfold portion
  positivity

/-- A positive fraction of the entire word, with a common
protection radius. Its size need not control the radius. -/
structure Lane (v : ℕ → Bool) (s q : ℕ) (d δ : ℝ) (C : Set ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ d
  small : 65536*δ ≤ 1/8
  meas : MeasurableSet C
  size : 4*32768*d ≤ phase.real C
  word : ∀ x ∈ C, ∀ y, Point y → |x-y| ≤ 65536*δ → y ∈ strip v s q

variable {v : ℕ → Bool} {δ d x y z T : ℝ} {s q n a : ℕ} {C : Set ℝ}

theorem lanes (v : ℕ → Bool) (s q : ℕ) :
    let d := portion (Spelling.mass v s) q
    d ∈ Ioc (0:ℝ) (1/200000) ∧ ∃ δ C, Lane v s q d δ C := by
  intro d
  have hp := Spelling.positive v s
  have hd := portion_pos hp q
  have hh := mul_pos hp (by positivity : (0:ℝ) < (7/20)^(q+1))
  have he : d ≤ 1/200000 := by
    have ht := mul_le_one₀ (Spelling.ceiling v s)
      (by positivity : (0:ℝ) ≤ (7/20)^(q+1))
      (pow_le_one₀ (by norm_num) (by norm_num : (7/20:ℝ) ≤ 1))
    unfold d portion
    linarith only [ht]
  obtain ⟨r,hr,C,hc,hm,hb⟩ := Spelling.robust (by positivity)
    (strip_size v s q) (fun _ => strip_open)
  let δ := min d (min (r/65536) (1/(8*65536)))
  have hδ : 0 < δ := lt_min hd (lt_min (by positivity) (by norm_num))
  have hδ' : δ ≤ min (r/65536) (1/(8*65536)) := min_le_right ..
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hδ'
  refine ⟨⟨hd,he⟩,δ,C,hδ,min_le_left ..,by linarith only [h₂],hc,?_,?_⟩
  · unfold d portion
    linarith only [hm,hh]
  exact fun _ hx _ hy hu => hb _ hx _ hy (hu.trans (by linarith only [h₁]))

theorem Lane.center (h : Lane v s q d δ C) (hy : Point y) (hc : gaussMap^[n] y ∈ C) :
    gaussMap^[n] y ∈ strip v s q :=
  h.word _ hc _ (hy.iter n) (by rw [sub_self,abs_zero]; have := h.pos; positivity)

theorem near_tail (hp : 0 < δ) (hd : radius x a T ≤ δ*mesh x n)
    (hy : y ∈ fan x n C) (hz : Point z) (hh : |y-z| ≤ 8*radius x a T)
    (he : gaussMap^[n] y ∈ Icc (65536*δ) (1-65536*δ)) :
    Agree n x z ∧ |gaussMap^[n] y-gaussMap^[n] z| ≤ 65536*δ := by
  obtain ⟨hy,ha,_⟩ := hy
  let r := 65536*δ
  have hr : 0 < r := mul_pos (by norm_num) hp
  have hj : |y-z| < len y n/2*r := by
    have he : mesh x n ≤ 2*len y n := by
      rw [mesh,same_Q ha]
      have he := (len_bounds y n).1
      rw [mul_comm,← div_div] at he
      linarith only [he]
    unfold r
    linarith only [hh,hd,mul_le_mul_of_nonneg_right he hp.le,mul_pos (positive x n) hp]
  obtain ⟨u,hv,ht⟩ := local_inverse hy hr (by linarith only [he.1])
    (by linarith only [he.2]) hj
  obtain ⟨he,hg⟩ := Scale.common_prefix hz
    (show u ∈ Ioo (0:ℝ) 1 from ⟨by linarith [hv.1,he.1],by linarith [hv.2,he.2]⟩) ht.symm
  refine ⟨agree ha he,?_⟩
  rw [hg]
  change |_ - u| ≤ r
  exact abs_le.mpr ⟨by linarith [hv.2],by linarith [hv.1]⟩

theorem Lane.cover (h : Lane v s q d δ C) (hd : radius x a T ≤ δ*mesh x n)
    (hy : y ∈ fan x n C) (hz : Point z) (hh : |y-z| ≤ 8*radius x a T) :
    Agree n x z ∧ Match v s q n z := by
  have hc := (h.center hy.1 hy.2.2).1
  obtain ⟨ha,hu⟩ := near_tail h.pos hd hy hz hh
    ⟨by linarith only [h.small,hc.1],by linarith only [h.small,hc.2]⟩
  exact ⟨ha,matched (h.word _ hy.2.2 _ (hz.iter n) hu)⟩

end
end Tidal.Cluster
