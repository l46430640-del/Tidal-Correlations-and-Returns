import Tidal.Cluster.Fringe

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

def radius (x : ℝ) (n : ℕ) (T : ℝ) := mesh x n/T^2

variable {A T x P d : ℝ} {n H k L : ℕ} {B : Set ℝ}

theorem radius_pos (x : ℝ) (n : ℕ) (ht : 0 < T) : 0 < radius x n T :=
  div_pos (positive ..) (sq_pos_of_pos ht)

/-- Over a portion of normalized length 1/(PT) the fraction lost is
bounded by the sum of a mesh term and an endpoint term. -/
theorem short (hA : 0 < A) (ht : 0 < T) (hp : 0 < P) (hd : 128*d ≤ 1)
    (ha : A ≤ d*T^2) (hl : (L+1:ℝ)*P ≤ d*T)
    (hb : ∀ y ∈ B, Point y ∧ Agree n x y)
    (hw : ∀ y ∈ B, ∀ z ∈ B, |y-z| ≤ mesh x n/(P*T)) :
    volume (B ∩ risk A (128*radius x n T) n L) ≤
      ENNReal.ofReal (10752*d*(mesh x n/(P*T))) := by
  have hu := positive x n
  have hh : 128*radius x n T ≤ mesh x n/(P*T) := by
    rw [radius]
    field_simp
    linarith only [hl,mul_nonneg (Nat.cast_nonneg (α := ℝ) L) hp.le,
      mul_le_mul_of_nonneg_right hd ht.le]
  refine (fringe hA (mul_pos (by norm_num) (radius_pos _ _ ht)) hh hb hw L).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have ht₁ := (div_le_iff₀ (sq_pos_of_pos ht)).mpr ha
  have ht₂ := (div_le_iff₀ ht).mpr hl
  apply le_trans (b := (10240*(A/T^2)+512*((L+1:ℝ)*P/T))*(mesh x n/(P*T)))
  · apply le_of_eq
    unfold radius mesh
    have := Q_pos x n
    field_simp
    ring
  exact mul_le_mul_of_nonneg_right (by linarith only [ht₁,ht₂]) (by positivity)

def cap (H k : ℕ) := (H+1:ℝ)^k

structure Room (A T : ℝ) (H k : ℕ) : Prop where
  large : 160000000800000001 ≤ H
  pos : 0 < A
  size : 0 < T
  fine : A ≤ T^2/200000
  square : cap H k^2 ≤ T
  enough : (H+1:ℝ)*cap H k ≤ T/200000

theorem Room.loss (r : Room A T H k) (hp : 0 < P) (hp' : P ≤ cap H k)
    (hb : ∀ y ∈ B, Point y ∧ Agree n x y)
    (hw : ∀ y ∈ B, ∀ z ∈ B, |y-z| ≤ mesh x n/(P*T)) :
    volume (B ∩ risk A (128*radius x n T) n H) ≤
      ENNReal.ofReal ((mesh x n/(P*T))/16) := by
  have ht := r.size
  refine (short r.pos ht hp (by norm_num : 128*((1:ℝ)/200000) ≤ 1)
    (by linarith only [r.fine]) ?_ hb hw).trans ?_
  · linarith only [r.enough,mul_le_mul_of_nonneg_left hp'
      (by positivity : 0 ≤ (H+1:ℝ))]
  apply ENNReal.ofReal_le_ofReal
  linarith only [show 0 ≤ mesh x n/(P*T) by have := positive x n; positivity]

theorem Room.spare (r : Room A T H k) (hp : 0 < P) (hp' : P ≤ cap H k) :
    400000000*P ≤ T := by
  have hc := hp.trans_le hp'
  have hh : (2000:ℝ) ≤ H := by exact_mod_cast (show 2000 ≤ H from le_trans (by decide) r.large)
  linarith only [r.enough,hp',hc,mul_le_mul_of_nonneg_right hh hc.le]

end
end Tidal.Cluster
