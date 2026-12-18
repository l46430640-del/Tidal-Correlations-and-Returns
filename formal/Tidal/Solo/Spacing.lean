import Tidal.Solo.Translate
import Tidal.Solo.Block
import Tidal.Solo.Crossing

open Set Filter Topology Real
namespace Tidal.Solo
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Scale

variable {A σ l a b t u v w c ε : ℝ} {E H : Set ℝ} {f : ℝ → ℝ} {n : ℕ}

theorem falling (h : Supply A σ l E H f) (hn : Streak.side σ n = -1)
    (ha : a ∈ H) (hb : b ∈ H) (he : a ≤ b) :
    offset (f l) n (f (l+a)) - offset (f l) n (f (l+b)) ∈ Icc (3/2*(b-a)) (6*(b-a)) := by
  rcases he.eq_or_lt with he | he
  · simp [he]
  have hd := h.chart.oriented (h.allowed _ ha) (h.allowed _ hb) (by linarith)
  have hh := h.chart.bounds (h.allowed _ ha) (h.allowed _ hb)
  rw [add_sub_add_left_eq_sub,abs_of_pos (sub_pos.mpr he)] at hh
  unfold Streak.side at hn
  unfold offset
  rcases h.chart.1 with rfl|rfl
  · rw [one_mul] at hd hn
    rw [abs_of_pos hd] at hh
    rw [hn]
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  rw [neg_one_mul] at hd hn
  rw [abs_of_neg (by linarith)] at hh
  rw [show (-1:ℝ)^n = 1 by linarith]
  exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

theorem spacing (h : Supply A σ l E H f) (hn : Streak.side σ n = -1)
    (ha : a ∈ H) (hb : b ∈ H) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (hvu : v < u)
    (hf : f (l+a) = branch (f l) n u) (hg : f (l+b) = branch (f l) n v) :
    a < b ∧ len (f l) n*(u-v)/12 ≤ b-a ∧ b-a ≤ 4/3*len (f l) n*(u-v) := by
  have hh := ratio (f l) n hv.1.le hu.2.le hvu
  have he : offset (f l) n (f (l+a))-offset (f l) n (f (l+b)) =
      (-1:ℝ)^n * (branch (f l) n u-branch (f l) n v) := by
    rw [hf,hg,offset,offset]; ring
  rw [← he] at hh
  have hab : a < b := by
    by_contra! he
    linarith only [he,hh.1,(falling h hn hb ha he).1,
      mul_pos (len_pos (f l) n) (sub_pos.mpr hvu)]
  obtain ⟨hl,hr⟩ := falling h hn ha hb hab.le
  exact ⟨hab,by linarith only [hr,hh.1],by linarith only [hl,hh.2]⟩

theorem shift_bound (h : Supply A σ l E H f) (ha : a ∈ H) (hp : 0 < a)
    (hu : u ∈ Ioo (0:ℝ) 1) (hf : f (l+a) = branch (f l) n u) : a ≤ len (f l) n := by
  have ht := supply_gap h ha hp
  have hv := Watch.diameter h.point ht.right (common_prefix ht.right hu hf).1
  linarith only [hp,ht.lower,hv]

/-- A third accessible phase is just beyond the boundary 1/4. Shift
both base rates by one common amount so they straddle it. -/
theorem bracket (h : Supply A σ l E H f) (hn : Streak.side σ n = -1)
    (ht : t ∈ H) (hp : 0 < a)
    (hb' : b < t) (hr : t ≤ len (f l) n)
    (hd : b-a < len (f l) n/30000)
    (ho : offset (f l) n (f (l+t)) ∈ Ioo (-(b-a)/2) 0)
    (hR : Room H c (len (f l) n)) (hc : c * len (f l) n / 12 < b-a) :
    ∃ ε ∈ H, 0 < ε ∧ b+ε < 2*len (f l) n ∧ a+ε ∈ H ∧ b+ε ∈ H ∧
      offset (f l) n (f (l+(a+ε))) ∈ Ioo 0 (len (f l) n/2000) ∧
      offset (f l) n (f (l+(b+ε))) ∈ Ioo (-(len (f l) n/2000)) 0 := by
  obtain ⟨ε,hε,⟨hl,hu⟩,h₁,h₂⟩ := hR _ _ _ hp hc hb' hr
  obtain ⟨h₃,h₄⟩ := falling h hn h₁ ht (by linarith)
  obtain ⟨h₅,h₆⟩ := falling h hn ht h₂ (by linarith)
  obtain ⟨ho₁,ho₂⟩ := ho
  refine ⟨ε,hε,by linarith,by linarith,h₁,h₂,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

end
end Tidal.Solo
