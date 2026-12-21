import Tidal.Mosaic.Select

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Mosaic
noncomputable section
open scoped NNReal

open Real Collar Quadrature Reduced
open scoped ContDiff ENat
variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {i j : ι}
  {P r x y A B E C s t u κ c θ : ℝ} {d e : Piece} {f : ι → Piece}
  {G g : World} {w : ι → World} {o : Turn.Orbit} {k : ℕ} {R V : ℝ → ℝ}
open Horizon Landing Regularity
variable {l h q ε δ : ℝ} {K J : Set ℝ}
variable {Z : ι → Option (Set ℝ)} {U : ι → Set ℝ} {T : ι → ℝ} {S : Set Launch} {D : ℝ}

def admissible (κ θ l h : ℝ) (z : Option (Set ℝ)) :=
  ∀ J, z = some J → (∀ x ∈ Icc l h, sin (θ+exp κ*x) ≠ 0) ∧
    IsOpen J ∧ ∃ q ∈ J, 1 < q

def Branch (o : Turn.Orbit) (κ c θ P s r l h δ t : ℝ) (z : Option (Set ℝ))
    (U : Set ℝ) (g G : World) :=
  (z = none ∧ G = g ∧ t = s ∧ U = Icc l h) ∨
    ∃ J, z = some J ∧ Selected o κ c θ P s r l h δ t J U G

structure Batch (o : Turn.Orbit) (κ c θ P s r δ : ℝ) (R : ℝ → ℝ) (a b : ι → ℝ)
    (Z : ι → Option (Set ℝ)) (g G : World) (w : ι → World) (T : ι → ℝ)
    (U : ι → Set ℝ) : Prop where
  radial : Radial o κ c θ P g
  time : o.a ≤ s
  left : Remaining R (rays g)
  short : R (clock o κ s) ≤ r
  loss : 0 < δ
  arcs : ∀ i, Branch o κ c θ P s r (a i) (b i) δ (T i) (Z i) (U i) g (w i)
  joined : Assembly P (clock o κ s) r a b g w G

omit [Fintype ι] in
theorem Room.span (h : Room P r a b) (i : ι) : b i-a i ≤ P := by
  have hu : a i-4*r < b i+4*r := by linarith [h.width i,h.margin]
  linarith only [h.margin,(h.fit i (left_mem_Icc.mpr hu.le)).1,(h.fit i (right_mem_Icc.mpr hu.le)).2]

theorem batch (ho : Generic.Survey o C) (hg : Radial o κ c θ P g) (hs : o.a ≤ s)
    (hr : Remaining R (rays g)) (hR : R (clock o κ s) ≤ r) (hw : Room P r a b)
    (hz : ∀ i, admissible κ θ (a i) (b i) (Z i)) (hδ : 0 < δ) (hE : 0 < E) (hk : 1 ≤ k) :
    ∃ G w T U, Batch o κ c θ P s r δ R a b Z g G w T U ∧
      Close k (clock o κ s) E (full G) (full g) := by
  let B := clock o κ s
  have h (i : ι) : ∃ G t K,
      Branch o κ c θ P s r (a i) (b i) δ t (Z i) K g G ∧ Solution P G ∧
      Tiling.confined (a i-r) (b i+r) P (G.record B) (g.record B) ∧
      Close k B E (full G) (full g) := by
    cases hh : Z i with
    | none =>
      exact ⟨g,s,Icc (a i) (b i),.inl ⟨rfl,rfl,rfl,rfl⟩,hg.toSolution,
        fun _ _ => Piece.germ ..,by intro x j n _; simp [hE.le]⟩
    | some J =>
      obtain ⟨hθ,hj,q,hJ,hq⟩ := hz i _ hh
      obtain ⟨G,t,K,h₁,h₂,h₃⟩ := select ho hg hs hr hR (hw.width i) (hw.span i) hθ hj hq hJ hδ hE hk
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hG⟩ := h₁.model
      exact ⟨G,t,K,.inr ⟨J,rfl,h₁⟩,hG.toSolution,h₂,h₃⟩
  choose w T U he using h
  obtain ⟨G,hG⟩ := exists_solution hw hg.toSolution (fun i => (he i).2.1)
    (fun i => (he i).2.2.1) (hg.active hs 0)
  exact ⟨G,w,T,U,⟨hg,hs,hr,hR,hδ,fun i => (he i).1,hG⟩,hG.close hE.le (fun i => (he i).2.2.2)⟩

def Follows (hg : Solution P g) (hG : Solution P G) (hp : 0 < P) (hD : 0 < D)
    (A B E : ℝ) (S : Set Launch) :=
  ∀ p ∈ S, ∀ t ∈ Icc A B, ‖rider hG hp hD A p t-rider hg hp hD A p t‖ < E

omit [Fintype ι] in
theorem prepare (hg : Solution P g) (hp : 0 < P) (hD : 0 < D)
    (hS : IsCompact S) (hE : 0 < E) (hε : 0 < ε) (k : ℕ) (A B : ℝ) :
    ∃ u > (0 : ℝ), ∀ {G}, ∀ H : Solution P G, Close (k+1) B u (full G) (full g) →
      Close k A E (full G) (full g) ∧ Follows hg H hp hD A B ε S := by
  obtain ⟨d,hd,hh⟩ := compact_flow hg hp hD A B hS hε
  obtain ⟨b,hb,he⟩ := tolerance hp (sol hg) k B |A-B| hE
  refine ⟨min d b,lt_min hd hb,fun {_} H h₀ => ?_⟩
  exact ⟨he _ (sol H) ((h₀.lower k.le_succ).relax (min_le_right ..)) _ le_rfl,
    hh H ((h₀.lower (by omega)).relax (min_le_left ..))⟩

theorem many (ho : Generic.Survey o C) (hg : Radial o κ c θ P g) (hs : o.a ≤ s)
    (hr : Remaining R (rays g)) (hR : R (clock o κ s) ≤ r) (hw : Room P r a b)
    (hz : ∀ i, admissible κ θ (a i) (b i) (Z i)) (hδ : 0 < δ)
    (hD : 0 < D) (hS : IsCompact S) (hE : 0 < E) (hε : 0 < ε) (k : ℕ) (A : ℝ) :
    ∃ G w T U, ∃ H : Batch o κ c θ P s r δ R a b Z g G w T U,
      Close k A E (full G) (full g) ∧
      Follows hg.toSolution H.joined.result hw.period hD A (clock o κ s) ε S := by
  obtain ⟨u,hu,hh⟩ := prepare hg.toSolution hw.period hD hS hE hε k A (clock o κ s)
  obtain ⟨G,w,T,U,H,he⟩ := batch ho hg hs hr hR hw hz hδ hu (k := k+1) (by omega)
  exact ⟨G,w,T,U,H,hh H.joined.result he⟩

end
end Tidal.Mosaic
