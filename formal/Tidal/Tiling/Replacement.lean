import Tidal.Tiling.Pattern

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tiling
noncomputable section
open scoped NNReal

open Collar Real
variable {a b w P x y δ A r : ℝ} {N : ℕ}
open Landing Takeoff Realize LocalWave
variable {κ ν c t q θ B C ε : ℝ} {o : Turn.Orbit} {m k : ℕ}
  {J : Set ℝ} {p : Piece} {W : Fin N → Wave} {f : Fin N → Piece}

def kept (w δ d : ℝ) := (1-δ)*w-2*d

def protects (o : Turn.Orbit) (κ ν c t θ r C ε : ℝ)
    (m : ℕ) (q : ℝ) (J : Set ℝ) (p : Piece) (z : ℝ) (W : Wave) (x : ℝ) :=
  Local o κ ν c m (margin q) J m t (θ+ν*z) r C ε W ∧
    |x-z| + 2*(C * exp (-Landing.clock o κ t)) < r ∧
    ∀ y, |y-x| ≤ 2*(C * exp (-Landing.clock o κ t)) →
      p.Germ ((trace W (Landing.clock o κ t)).move (-z)) y

def protectedBy (o : Turn.Orbit) (κ ν c t θ r C ε : ℝ)
    (m : ℕ) (q : ℝ) (J : Set ℝ) (p : Piece) (x : ℝ) :=
  ∃ z W, protects o κ ν c t θ r C ε m q J p z W x

structure Replacement (o : Turn.Orbit) (κ ν c t θ a b P w δ B r C ε : ℝ) (m : ℕ) (q : ℝ)
    (J : Set ℝ) (p : Piece) (K : Set ℝ) : Prop where
  valid : ∀ x, p.Valid x
  loop : p.move P = p
  support : confined a b P p (base o ν c t θ)
  small : ∀ x, Cost (Landing.clock o κ t) w B (m-1) p (base o ν c t θ) x
  compact : IsCompact K
  subset : K ⊆ Icc a b
  measure : volume.real (Icc a b \ K) = (b-a)*(δ+2*(C*exp (-Landing.clock o κ t))/w)
  charts : ∃ (N : ℕ) (W : Fin N → Wave),
    K = islands a w (kept w δ (C*exp (-Landing.clock o κ t))) N ∧
    ∀ x ∈ K, ∃ i : Fin N, protects o κ ν c t θ r C ε m q J p (site a w i) (W i) x

theorem Replacement.protect {K : Set ℝ}
    (h : Replacement o κ ν c t θ a b P w δ B r C ε m q J p K)
    (x : ℝ) (hx : x ∈ K) : protectedBy o κ ν c t θ r C ε m q J p x := by
  obtain ⟨N,W,_,he⟩ := h.charts
  obtain ⟨i,hi⟩ := he x hx
  exact ⟨_,_,hi⟩

namespace Pattern
variable (h : Pattern o κ ν c t θ a b P w δ B r C ε m q J W f)
include h

theorem chart (hx : x ∈ islands a w (kept w δ (C*exp (-Landing.clock o κ t))) N) :
    ∃ i : Fin N, protects o κ ν c t θ r C ε m q J (pattern a w P f (base o ν c t θ))
      (site a w i) (W i) x := by
  obtain ⟨i,hi⟩ := belongs.mp hx
  have hu := h.at_site i
  have hw : (1-δ)*w < w := mul_lt_of_lt_one_left h.mesh.width (sub_lt_self _ h.fraction)
  unfold kept at hi
  refine ⟨i,hu.1,by linarith [hu.2.1],fun y hy => ?_⟩
  have he : centers a w P (i,0) = site a w i := by simp [centers]
  have hm : |y-centers a w P (i,0)| ≤ (1-δ)*w := by rw [he]; linarith [abs_sub_le y x (site a w i)]
  have hv := h.fitted.model hm
  rw [he] at hv
  exact hv

theorem protect (hx : x ∈ islands a w (kept w δ (C*exp (-Landing.clock o κ t))) N) :
    protectedBy o κ ν c t θ r C ε m q J (pattern a w P f (base o ν c t θ)) x := by
  obtain ⟨i,hi⟩ := h.chart hx
  exact ⟨_,_,hi⟩

theorem replace (hc : 0 ≤ C)
    (ht : 2*(C*exp (-Landing.clock o κ t)) ≤ (1-δ)*w) :
    Replacement o κ ν c t θ a b P w δ B r C ε m q J (pattern a w P f (base o ν c t θ))
      (islands a w (kept w δ (C*exp (-Landing.clock o κ t))) N) := by
  have hw : (1-δ)*w < w := mul_lt_of_lt_one_left h.mesh.width (sub_lt_self _ h.fraction)
  exact ⟨fun x => (h.fitted.whole x).1,h.mesh.loop h.fits (periodic h.period _ _ _ _) f,
    h.outside,fun x => (h.fitted.whole x).2,compact ..,
    h.mesh.subset ((sub_le_self _ (by positivity)).trans hw.le),
    h.mesh.collars (by positivity) h.fraction ht,N,W,rfl,fun _ => h.chart⟩

end Pattern

theorem construct (hm : Mesh a b w N) (hp : ν*P = 2*π) (hf : b-a ≤ P)
    (ht : o.a ≤ t) (hb : 0 ≤ B) (hd : 0 < δ) (hc : 0 ≤ C)
    (he : 2*(C*exp (-Landing.clock o κ t)) ≤ (1-δ)*w)
    (hs : ∀ x ∈ Icc a b, ∃ W p,
      placed o κ ν c m q J t (θ+ν*x) r C ε w δ B W p) :
    ∃ p K, Replacement o κ ν c t θ a b P w δ B r C ε m q J p K := by
  choose W f hu using fun i => hs _ (hm.site_mem i)
  have h : Pattern o κ ν c t θ a b P w δ B r C ε m q J W f := ⟨hm,hp,hf,ht,hb,hd,hu⟩
  exact ⟨_,_,h.replace hc he⟩

end
end Tidal.Tiling
