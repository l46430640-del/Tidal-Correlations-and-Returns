import Tidal.Insertion.Chosen

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Insertion
noncomputable section
open scoped NNReal

open Real Quadrature Reduced
open scoped ContDiff ENat
variable {g G W : World} {P L t A B E c x y z r d ε F κ θ : ℝ} {o : Turn.Orbit}
  {k j : ℕ} {p : Weaver.Point} {m : Pilot.Charge} {u v : Collar.Piece}
open Homogeneous
variable {w : Turn.State} {ν : ℝ}
open Landing Horizon Regularity
variable {C a b D H δ : ℝ} {R : ℝ → ℝ} {V : World}
open Mosaic
variable {ι : Type} [Fintype ι] {l h : ι → ℝ} {i : ι} {Y : ι → World}
  {Z : ι → Option (Set ℝ)} {U : ι → Set ℝ} {T : ι → ℝ} {J : Set ℝ}
  {α β : ℝ}
omit [Fintype ι] in
theorem later (hg : Homogeneous.Branch P g) (hp : 0 < P) (hd : 0 < d)
    (hr : 0 < r) (β : ℝ) (A : ℝ) :
    ∃ E ≥ A, β⁻¹*exp (-E) ≤ r ∧
      ∀ k, ∀ ε > (0 : ℝ), ∃ o κ c L F D W R, Chosen P E d r ε k g o κ c L F D W R := by
  obtain ⟨a,b,C,ha,hb,hb',hc,hw⟩ := envelope hg
  have ht := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot (G := ℝ))
  have h₀ : Tendsto (fun E => β⁻¹*exp (-E)) atTop (𝓝 0) := by
    simpa using! ht.const_mul β⁻¹
  have h₁ : Tendsto (fun E => 2*exp (-E)/b) atTop (𝓝 0) := by
    simpa using! (ht.const_mul 2).div_const b
  obtain ⟨E,hA,hE,hE'⟩ := ((eventually_ge_atTop A).and
    ((h₀.eventually (ge_mem_nhds hr)).and (h₁.eventually (ge_mem_nhds hr)))).exists
  refine ⟨E,hA,hE,fun k ε he => ?_⟩
  exact choose hg hp hd he ha hb hb' hc (hw E).1 (hw E).2 hE' k

theorem same_outside (hb : Assembly L E r l h W Y V)
    (hs : ∀ i, band l h r i ⊆ Ioo d (P-d)) (hl : P < L)
    (hx : x ∈ Icc 0 P) (hy : x ∉ Ioo d (P-d)) : (V.record E).Germ (W.record E) x := by
  have hz : x ∈ Ico 0 L := ⟨hx.1,hx.2.trans_lt hl⟩
  rw [hb.record]
  apply Mosaic.outside
  intro i
  apply hb.room.quiet hb.support
  rintro ⟨n,hn⟩
  have hu := existsUnique_sub_zsmul_mem_Ico hb.room.period x 0
  rw [zero_add] at hu
  have he : n = 0 := hu.unique (by rw [zsmul_eq_mul]; exact Ioo_subset_Ico_self (hb.room.fit i hn))
    (by simpa)
  subst n
  exact hy (hs i (by simpa using hn))

omit [Fintype ι] in
theorem change_period (hw : Room P r l h) (hl : P < L) : Room L r l h :=
  ⟨hw.period.trans hl,hw.margin,hw.width,fun i _ hx =>
    ⟨(hw.fit i hx).1,(hw.fit i hx).2.trans hl⟩,hw.apart⟩

omit [Fintype ι] in
theorem act_germ {P' : ℝ} (hv : Solution L V) (hw : Solution P' W)
    (he : (V.record E).Germ (W.record E) x) (F : ℝ) :
    ((act F V).record E).Germ ((act F W).record E) x :=
  (eventually_eventually_nhds.mpr he).mono fun _ hy => same (match_at (agree hv hw hy) F)

namespace Chosen
variable (q : Chosen P E d r ε k g o κ c L F D W R)
include q

omit [Fintype ι] in
theorem paste (hp : 0 < P) (hg : Homogeneous.Branch P g) (hd : 0 < d)
    (he : 0 < ε) (hv : Solution L V)
    (hu : ∀ x ∈ Icc 0 P, x ∉ Ioo d (P-d) → (V.record E).Germ (W.record E) x)
    (hc : Close k E (ε/(1+exp (-F))) (full V) (full W)) :
    ∃ G, Installed P E d g (act F V) G ∧ Close k E (ε+ε) (full G) (full g) := by
  have h₀ := cost hc (by positivity) F
  rw [mul_div_cancel₀ _ (by positivity)] at h₀
  exact place hp hg hd (law q.radial.toSolution F) (law hv F) q.match_at
    (fun x hx hy => act_germ hv q.radial.toSolution (hu x hx hy) F) q.fits he.le h₀

omit [Fintype ι] in
theorem single (hp : 0 < P) (hg : Homogeneous.Branch P g) (hd : 0 < d) (he : 0 < ε) :
    ∃ G, Installed P E d g (act F W) G ∧ Close k E (ε+ε) (full G) (full g) :=
  q.paste hp hg hd he q.radial.toSolution (fun _ _ _ => Collar.Piece.germ ..)
    (by intro x i j _; simp; positivity)

end Chosen

end
end Tidal.Insertion
