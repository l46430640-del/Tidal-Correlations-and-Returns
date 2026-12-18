import Tidal.Scale.Contrast
import Tidal.Scale.Borders
import Tidal.Scale.Tails

open Set Filter Topology Real
namespace Tidal.Scale
open BianchiIX Entropy Deviation Crossover

/-! One step at two fixed base rates. Both tests can already have
split at one rate while both pairs still agree far into the future
at the other. The two amplitude sets may be thinned in advance. -/

variable {x x' y y' A σ l m δ ε : ℝ} {E H : Set ℝ} {f : ℝ → ℝ} {n k : ℕ}

def Earlier (x x' y y' : ℝ) (k : ℕ) :=
  ∃ j, differs x x' j ∧ digit x j ≠ digit x' j ∧
    ∀ i ≤ j+k, ¬differs y y' i ∧ digit y i = digit y' i

theorem Earlier.delay (h : Earlier x x' y y' k) (hb : differs y y' (gap y y'))
    (hd : digit y (Echo.splitAt y y') ≠ digit y' (Echo.splitAt y y')) :
    gap x x'+k < gap y y' ∧ Echo.splitAt x x'+k < Echo.splitAt y y' := by
  obtain ⟨j,h₁,h₂,h⟩ := h
  have hu : gap x x' ≤ j := Nat.sInf_le h₁
  have hv : Echo.splitAt x x' ≤ j := Nat.sInf_le h₂
  exact ⟨(Nat.add_le_add_right hu k).trans_lt (lt_of_not_ge fun he => (h _ he).1 hb),
    (Nat.add_le_add_right hv k).trans_lt (lt_of_not_ge fun he => hd (h _ he).2)⟩

-- An oriented approach to either of two successive ones lets us
-- substitute a three, changing both tests at once.
private theorem switch_at (p : Supply A σ l E H f) (h₁ : digit (f l) n = 1)
    (h₂ : Streak.side σ n = -1) (h₃ : Available f l σ δ H n {[3]}) :
    ∃ ε ∈ H, ε ∈ Ioo 0 δ ∧ differs (f l) (f (l+ε)) n ∧
      digit (f l) n ≠ digit (f (l+ε)) n ∧ ε*Q (f l) n^2 ≤ 1 := by
  obtain ⟨z,hz,hz'⟩ := h₃
  have hu : 1/2 < gaussMap^[n] (f l) := by
    have hi := p.point.reciprocal n
    rw [h₁,Nat.cast_one] at hi
    have he : 1/gaussMap^[n] (f l) < 2 := by linarith only [hi,(p.point.iter (n+1)).1.2]
    rw [div_lt_iff₀ (p.point.iter n).1.1] at he
    linarith
  have hv : gaussWord [3] z ∈ Ioo (0:ℝ) (1/3) := by
    simpa using last_digit hz (le_refl 3)
  have hv' : gaussWord [3] z ∈ Ioo (0:ℝ) 1 := ⟨hv.1,by linarith [hv.2]⟩
  obtain ⟨ε,hε,hd,he⟩ := hz' [3] (by simp) (by rw [h₂]; linarith only [hv.2,hu])
  have hy := (p.chart.2.2 _ (p.allowed _ hε)).1
  have ht := (common_prefix hy hv' he).2
  refine ⟨ε,hε,hd,?_,?_,?_⟩
  · simp [differs,bit,ht,show ¬gaussMap^[n] (f l) < median by linarith [Streak.center.2],
      show gaussWord [3] z < median by linarith [hv.2,Streak.center.1]]
  · rw [h₁,(head hz (by decide : 1 ≤ 3) ht).1]; decide
  have h := (p.chart.bounds p.base (p.allowed ε hε)).1
  rw [add_sub_cancel_left,abs_of_pos hd.1,abs_sub_comm] at h
  have hh := (coarse p.point rfl hv' he).1
  have hl : ε ≤ |f l-f (l+ε)| := by linarith only [h,hd.1]
  exact (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans (hh.trans (by
    rw [abs_le]
    constructor <;> linarith only [hv.1,hv.2,hu,(p.point.iter n).1.2]))

private theorem hold (p : Supply A σ l E H f) (hε : ε ∈ H) (hp : 0 < ε)
    (h : ε*Q (f l) (n+2)^2 ≤ 1/16) (h₁ : digit (f l) (n-1) = 1) :
    ∀ i < n, ¬differs (f l) (f (l+ε)) i ∧ digit (f l) i = digit (f (l+ε)) i := by
  have hh := (p.chart.bounds p.base (p.allowed _ hε)).2
  rw [add_sub_cancel_left,abs_of_pos hp,abs_sub_comm] at hh
  have hm := Q_pos (f l) (n+2)
  have hw : 6*ε < 3/2 * (1/(2*Q (f l) (n+2)^2)) := by
    rw [← mul_div_assoc,lt_div_iff₀ (by positivity)]
    linarith only [h]
  have hd := inside (n := n) p.point (hh.trans_lt (hw.trans_le
    (mul_le_mul_of_nonneg_left (len_bounds ..).1 (by norm_num))))
  have hy := (p.chart.2.2 _ (p.allowed _ hε)).1
  have ha : Agree n (f l) (f (l+ε)) := same_word.mpr (hy.eq_word hd).symm
  intro i hi
  refine ⟨fun hb => ?_,Streak.matching p.point hy ha hi⟩
  have hc := Watch.locked p.point hd hb (show i ≤ n-1 by omega) (by omega)
  omega

private theorem choose_step (p : Supply A σ l E H f) (q : Supply A σ m E H f)
    (hδ : 0 < δ) (k : ℕ) : ∀ᶠ n in atTop, Contrast (f l) (f m) k n →
    ∃ ε ∈ H, ε ∈ Ioo 0 δ ∧ Earlier (f l) (f (l+ε)) (f m) (f (m+ε)) k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (p.available hδ (P := {[3]}) (by simp [Echo.Legal]))
  filter_upwards [eventually_ge_atTop N] with n hn hc
  obtain ⟨hx,hx',hy,hq⟩ := hc
  obtain ⟨j,h₁,h₂,hu,hv⟩ : ∃ j, n ≤ j ∧ j ≤ n+1 ∧ digit (f l) j = 1 ∧ Streak.side σ j = -1 := by
    rcases p.chart.1.side n with he|he
    · refine ⟨n+1,by omega,le_rfl,hx',?_⟩
      rw [Streak.side,pow_succ,← mul_assoc,← Streak.side,he,one_mul]
    exact ⟨n,le_rfl,by omega,hx,he⟩
  obtain ⟨ε,hε,hd,hb,hc,he⟩ := switch_at p hu hv (hN _ (hn.trans h₁))
  refine ⟨ε,hε,hd,j,hb,hc,fun i hi => hold (n := n+k+2) q hε hd.1 ?_ ?_ i (by omega)⟩
  · rw [show n+k+2+2 = n+(k+4) by omega]
    have hh := pow_le_pow_left₀ (mul_nonneg (by norm_num) (Q_pos ..).le)
      (hq.trans (Q_mono _ h₁)) 2
    linarith only [he,mul_le_mul_of_nonneg_left hh hd.1.le]
  exact hy

/-- In every right density one set of common admissible steps the
ambiguity of both integer splits is unbounded. The base rates stay fixed. -/
theorem common_step (p : Supply A σ l E H f) (q : Supply A σ m E H f)
    (h : Paired (f l) (f m)) (k : ℕ) :
    ∃ᶠ ε in 𝓝[H] 0, Earlier (f l) (f (l+ε)) (f m) (f (m+ε)) k ∨
      Earlier (f m) (f (m+ε)) (f l) (f (l+ε)) k := by
  by_contra! hs
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp hs
  obtain ⟨n,hn,h₁,h₂⟩ := ((contrast p.point q.point h k).and_eventually
    ((choose_step p q hδ k).and (choose_step q p hδ k))).exists
  have hb {ε : ℝ} (hε : ε ∈ H) (he : ε ∈ Ioo 0 δ) : ε ∈ Metric.ball (0:ℝ) δ ∩ H :=
    ⟨by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos he.1]; exact he.2,hε⟩
  rcases hn with hn|hn
  · obtain ⟨ε,hε,he,h⟩ := h₁ hn
    exact (hd (hb hε he)).1 h
  obtain ⟨ε,hε,he,h⟩ := h₂ hn
  exact (hd (hb hε he)).2 h

end Tidal.Scale
