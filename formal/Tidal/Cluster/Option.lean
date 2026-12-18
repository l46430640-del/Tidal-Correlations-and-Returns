import Tidal.Cluster.Partners
import Tidal.Cluster.Dates

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

structure Option (R : ℕ) (Z ε x y u v : ℝ) (a n t : ℕ) : Prop where
  early : a ≤ n
  count : Echo.splitAt u v = n
  date : gap u v = t
  across : Rival.History x y a
  left : Fits R Z ε x u a
  right : Fits R Z ε y v a

variable {x y u v d T A σ V ε l m Z : ℝ} {E : Set ℝ} {f : ℝ → ℝ}
  {R s H a n p j k : ℕ}

theorem Hit.motion {b : ℕ → Bool} (h : Hit b A T n n p x) (ht : 0 < T) (hx : Point x)
    (hf : Scale.Calibrated V σ E f)
    (hl : l ∈ E) (hl' : l+ε ∈ E) (hm : m ∈ E) (hm' : m+ε ∈ E)
    (ha : Agree p x (f l)) (hb : Agree p x (f m)) :
    |l-m| ≤ 2*radius x n T ∧ |f (l+ε)-f (m+ε)| ≤ 8*radius x n T := by
  have h₀ := close hx (hf.2.2 _ hl).1 ha ht h.speed
  have h₁ := close hx (hf.2.2 _ hm).1 hb ht h.speed
  have hh := (hf.bounds hm hl).1
  have hv := (hf.bounds hm' hl').2
  rw [add_sub_add_right_eq_sub] at hv
  rw [abs_sub_comm] at h₀
  constructor <;> linarith only [abs_sub_le (f l) x (f m),hh,hv,h₀,h₁,abs_nonneg (l-m)]

private theorem before (h : 3 ≤ digit x a) (hx : Point x) (hy : Point y)
    (ha : a ≤ n) (he : Agree n x y) (hd : digit y n ≥ 3) :
    3 ≤ digit y a := by
  rcases ha.eq_or_lt with he'|he'
  · exact he'.symm ▸ hd
  rwa [← label hx hy he he']

theorem Hit.record {z : ℕ → Bool} {w t : ℕ} {δ : ℝ}
    (h : Hit (stencil w z) (grid R k H) T a a (a+w+(s+1)) x)
    (hr : Ready δ x (grid R k H) T a) (hR : 1 < R) (hz : Z ≤ top k H)
    (he : ε ∈ Ioc (0:ℝ) (mesh x a))
    (hx : Base x) (hy : Base y) (hu : Base u) (hv : Base v)
    (hu' : Agree (a+w+(s+1)) x u) (hy' : Agree (a+w) x y) (hv' : Agree (a+w) x v)
    (hy₃ : 3 ≤ digit y (a+w)) (hv₃ : 3 ≤ digit v (a+w))
    (hc : y ∉ risk (grid R k H) (64*radius x a T) a a)
    (hd : |y-v| ≤ 8*radius x a T)
    (hn : Echo.splitAt u v = a+w) (hg : gap u v = t) :
    Option R Z ε x y u v a (a+w) t := by
  have ha := Nat.le_add_right a w
  have hl := h.toBlock.copy hx.typical.1 hu.typical.1 hu'
  have hv₁ := hv'.mono ha
  have hy₁ := hy'.mono ha
  have hm := same_mesh hy₁
  have hm' : radius x a T = radius y a T := by rw [radius,radius,hm]
  have h₁ : 3 ≤ digit x a := le_trans (by decide) (h.start h.nonempty)
  have hy₂ := before h₁ hx.typical.1 hy.typical.1 ha hy' hy₃
  have hv₂ := before h₁ hx.typical.1 hv.typical.1 ha hv' hv₃
  refine ⟨ha,hn,hg,past hx hy hy₁ h₁ hy₂,
    hr.fits hR hz he h.clear hx hu (hu'.mono h.le) ?_ h₁
      (le_trans (by decide) (hl.start h.nonempty)),
    (hr.move hy₁).fits hR hz (hm ▸ he) (hm' ▸ hc) hy hv
      (agree hy₁.symm hv₁) (hm' ▸ hd) hy₂ hv₂⟩
  linarith only [close hx.typical.1 hu.typical.1 hu' hr.pos h.speed,radius_pos x a hr.pos]

theorem Hit.option {z : ℕ → Bool} {w q : ℕ} {δ : ℝ} {C : Set ℝ}
    (h : Hit (stencil w z) (grid R k H) T a a (a+w+(s+1)) x)
    (hr : Ready δ x (grid R k H) T a) (hR : 1 < R) (hz : Z ≤ top k H)
    (he : ε ∈ Ioc (0:ℝ) (mesh x a))
    (hx : Base x) (hy : Base y) (hu : Base u) (hv : Base v)
    (hu' : Agree (a+w+(s+1)) x u) (hb : Delay u (a+w+(s+1)) j) (hj : j ≤ q)
    (hs : Lane z s q d δ C) (hw : y ∈ fan x (a+w) C)
    (hc : y ∉ risk (grid R k H) (64*radius x a T) a a)
    (hd : |y-v| ≤ 8*radius x a T) :
    Option R Z ε x y u v a (a+w) (a+w+(s+1)+j) := by
  have hn : a+w < a+w+(s+1) := by omega
  have hl := h.toBlock.copy hx.typical.1 hu.typical.1 hu'
  have h₂ := (matched (hs.center hy.typical.1 hw.2.2)).start
  obtain ⟨hv',hh⟩ := hs.cover (hr.width (h.scale hn)) hw hv.typical.1 hd
  obtain ⟨h₃,h₄⟩ := dates hu hv (agree (hu'.mono hn.le).symm hv') hl hb hh hj
  exact h.record hr hR hz he hx hy hu hv hu' hw.2.1 hv' h₂.ge hh.start.ge hc hd h₃ h₄

end
end Tidal.Cluster
