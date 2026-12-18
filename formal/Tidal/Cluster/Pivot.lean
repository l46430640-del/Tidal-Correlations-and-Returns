import Tidal.Cluster.Dates
import Tidal.Cluster.Partners
import Tidal.Rival.Collision

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy Deviation Crossover

/-- The two cuts are separated. A small displacement can cross either
one without crossing the other. -/
def cut (j : Fin 2) : ℝ := if j = 0 then median else 1/4

def Pivot (σ θ : ℝ) (j : Fin 2) (p : ℕ) (x : ℝ) :=
  0 < Streak.side σ p*(cut j-gaussMap^[p] x) ∧ |gaussMap^[p] x-cut j| < θ/4096

def Order (j : Fin 2) (p g n : ℕ) :=
  if j = 0 then g = p ∧ p < n else n = p ∧ p < g

variable {A C d B η σ θ ε x y : ℝ} {p n : ℕ} {j : Fin 2}

theorem cut_bounds (j : Fin 2) : cut j ∈ Icc (1/4:ℝ) (3/7) := by
  unfold cut
  split
  · exact ⟨by linarith [Streak.center.1],Streak.center.2.le⟩
  constructor <;> norm_num

theorem pivots {E : Set ℝ} {f : ℝ → ℝ} (ha : Rival.Reaches (f '' E) x)
    (hs : Streak.Sign σ) (ht : θ ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ i in atTop, ∃ l : Fin 2 → ℝ, ∀ j, l j ∈ E ∧
      Agree (i+1) x (f (l j)) ∧ Pivot σ θ j (i+1) (f (l j)) := by
  suffices ∀ᶠ i in atTop, ∀ j : Fin 2, ∃ z ∈ E,
      Agree (i+1) x (f z) ∧ Pivot σ θ j (i+1) (f z) from
    this.mono (fun _ h => Classical.skolem.mp h)
  refine eventually_all.mpr fun j => ?_
  obtain ⟨hl,hu⟩ := cut_bounds j
  filter_upwards [ha (cut j-θ/4096) (cut j) (by linarith [ht.2]) (by linarith)
    (by linarith [ht.1]),ha (cut j) (cut j+θ/4096) (by linarith)
    (by linarith [ht.2]) (by linarith [ht.1])] with i h₁ h₂
  rcases hs.side (i+1) with he|he
  · obtain ⟨_,⟨z,hz,rfl⟩,hh,hg⟩ := h₁
    refine ⟨z,hz,hh,by rw [he,one_mul]; exact sub_pos.mpr hg.2,?_⟩
    rw [abs_of_neg (sub_neg.mpr hg.2)]
    linarith only [hg.1]
  obtain ⟨_,⟨z,hz,rfl⟩,hh,hg⟩ := h₂
  refine ⟨z,hz,hh,by rw [he,neg_one_mul,neg_sub]; exact sub_pos.mpr hg.1,?_⟩
  rw [abs_of_pos (sub_pos.mpr hg.1)]
  linarith only [hg.2]

theorem Pivot.cross (h : Pivot σ θ j p x) (hs : Streak.Sign σ) (ht : θ ≤ 1)
    (he : ε ∈ Ioo (θ*(mesh x p/4096)) (mesh x p/4096))
    (t : Rival.Trial A C d B η σ ε x y) :
    Agree p x y ∧ |gaussMap^[p] y-cut j| < 1/100 ∧
      ((gaussMap^[p] x < cut j ∧ cut j < gaussMap^[p] y) ∨
       (gaussMap^[p] y < cut j ∧ cut j < gaussMap^[p] x)) := by
  have hx := t.left.typical.1
  have hy := t.right.typical.1
  have hd : |x-y| < len x p/2*(1/125) := by
    have hh : mesh x p ≤ 2*len x p := by
      have hh := (len_bounds x p).1
      rw [mul_comm,← div_div] at hh
      unfold mesh
      linarith only [hh]
    linarith only [he.2,t.upper,hh,positive x p]
  have hl := (cut_bounds j).1
  have hu := (cut_bounds j).2
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h.2
  obtain ⟨z,hz,hz'⟩ := local_inverse hx (by norm_num : (0:ℝ)<1/125)
    (by linarith only [h₁,hl,ht]) (by linarith only [h₂,hu,ht]) hd
  obtain ⟨ha,hg⟩ := Scale.common_prefix hy
    (show z ∈ Ioo (0:ℝ) 1 from ⟨by linarith [hz.1],by linarith [hz.2]⟩) hz'.symm
  have hw := Streak.monotone hx hy ha hs t.direction
  have hv : θ/4096 < |gaussMap^[p] x-gaussMap^[p] y| := by
    refine lt_of_lt_of_le ?_ (gain hx hy ha).1
    have hh : θ*(mesh x p/4096) < |x-y| := by
      linarith only [he.1,t.lower,abs_nonneg (x-y)]
    have hi := mul_lt_mul_of_pos_right hh (sq_pos_of_pos (Q_pos x p))
    rw [mul_assoc,div_mul_eq_mul_div,cancel] at hi
    linarith only [hi]
  refine ⟨ha,by rw [hg,abs_lt]; constructor <;> linarith only [hz.1,hz.2,h₁,h₂,ht],?_⟩
  have hc := h.1
  rcases hs.side p with hh|hh
  · rw [hh,one_mul,sub_pos] at hc hw
    rw [abs_of_neg (sub_neg.mpr hw)] at hv
    exact .inl ⟨hc,by linarith only [h₁,hv]⟩
  rw [hh,neg_one_mul,neg_sub,sub_pos] at hc hw
  rw [abs_of_pos (sub_pos.mpr hw)] at hv
  exact .inr ⟨by linarith only [h₂,hv],hc⟩

end
end Tidal.Cluster
