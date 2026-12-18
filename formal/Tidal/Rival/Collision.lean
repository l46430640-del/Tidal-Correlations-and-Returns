import Tidal.Rival.Pair
import Tidal.Alert.Band

open Set Filter Topology Real
namespace Tidal.Rival
noncomputable section
open BianchiIX Entropy Deviation Crossover
open Echo (splitAt)
open Alert (Value)

variable {A C d B η σ b ε r c x y z w : ℝ} {k i R : ℕ}

structure Trial (A C d B η σ ε x y : ℝ) : Prop where
  left : Base x
  right : Base y
  direction : 0 < σ*(y-x)
  lower : 3/2*ε ≤ |x-y|
  upper : |x-y| ≤ 6*ε
  ready : 2*log (m ε) ≤ splitAt x y
  bits : Alert.split Prod.fst x y (gap x y)
  counts : Alert.split Prod.snd x y (splitAt x y)
  sampled : ∀ a ≤ splitAt x y, 2*log (m ε) ≤ a → ∀ u ∈ ({x,y} : Set ℝ),
    ∀ P, Value A C d B η u a P → Watch.Sampled u ε a P

/-- Every site can give the same past bits, completed lengths and
current rounded scalars. Only the earlier length starting here and
the following bit have yet to distinguish the two experiments. -/
structure Collision (R : ℕ) (A C d B η b ε x y z w : ℝ) (i k : ℕ) : Prop where
  late : 1 < m ε
  calibrated : 2*log (m ε) ≤ i
  early : gap z w = i+1 ∧ splitAt z w = i
  apart : i+1+k < gap x y ∧ i+1+k < splitAt x y
  past : ∀ u ∈ ({x,y,z,w} : Set ℝ), History x u i
  readings : ∀ a ≤ i, 2*log (m ε) ≤ a → ∀ u ∈ ({x,y,z,w} : Set ℝ),
    ∀ P, Value A C d B η u a P →
      Grid.Coincide R (2*Streak.level 1 ε+b) (gaussMap^[a] x) P (i-a)

theorem Pair.collision (p : Pair R σ r c b ε x z i) (hs : Streak.Sign σ)
    (hr : r ∈ Ioo (0:ℝ) (1/4096)) (hc : Interior k r c)
    (h : Trial A C d B η σ ε x y) (h' : Trial A C d B η σ ε z w) :
    Collision R A C d B η b ε x y z w i k := by
  have ht := p.band
  have hw := width_pos x i
  have hb : 6*r*width x i ≤ width x i := by
    linarith only [mul_le_mul_of_nonneg_right hr.2.le hw.le,hw]
  have hd : |x-y| ≤ 6*r*width x i := by linarith only [ht.2,h.upper]
  have hd' : |z-w| ≤ 6*r*width x i := by linarith only [ht.2,h'.upper]
  obtain ⟨hy,hn,hg⟩ := late h.left h.right p.large hr.1 hc p.inside hd h.bits h.counts
  obtain ⟨hw',hn',hg'⟩ := early h'.left h'.right
    (show 16 ≤ jump z i by rw [← (same p.shared).2]; exact p.large)
    hr hs h'.direction p.edge
    (by rw [← (same p.shared).1]; linarith only [ht.1,h'.lower])
    (by rw [← (same p.shared).1]; exact hd')
  have hz := origin h.left h'.left p.shared p.large
  have ho := (Watch.diameter h.left.typical.1 h'.left.typical.1 p.shared).trans
    (comparable x i).2
  have hx : History x x i := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  refine ⟨p.scale.1,hn' ▸ h'.ready,⟨hg',hn'⟩,⟨hg,hn⟩,?_,?_⟩
  · intro u hu
    simp only [mem_insert_iff,mem_singleton_iff] at hu
    rcases hu with rfl|rfl|rfl|rfl
    · exact hx
    · exact hy
    · exact hz
    exact hz.trans hw'
  intro a ha hm u hu P hP
  have h₁ := h.sampled a (by omega) hm
  have h₂ := h'.sampled a (by omega) hm
  have he {v : ℝ} (hv : Point v) (hh : Agree i x v) (hd : |x-v| ≤ 2*width x i) :=
    p.scale.2 v hv hh hd a ha P
  simp only [mem_insert_iff,mem_singleton_iff] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact he h.left.typical.1 hx.1 (by simp; linarith) (h₁ _ (by simp) P hP)
  · exact he h.right.typical.1 hy.1 (by linarith only [hd,hb,hw]) (h₁ _ (by simp) P hP)
  · exact he h'.left.typical.1 hz.1 (by linarith only [ho,hw]) (h₂ _ (by simp) P hP)
  exact he h'.right.typical.1 (hz.trans hw').1
    (by linarith only [abs_sub_le x z u,ho,hd',hb]) (h₂ _ (by simp) P hP)

theorem Pair.close (p : Pair R σ r c b ε x z i) (hx : Point x) (hz : Point z)
    (hr : 0 < r) : |x-z| ≤ 2/r*ε := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hr]
  have h := (Watch.diameter hx hz p.shared).trans (comparable x i).2
  linarith only [mul_le_mul_of_nonneg_right h hr.le,p.band.1]

end
end Tidal.Rival
