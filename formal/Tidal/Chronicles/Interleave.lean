import Tidal.Chronicles.Joined
import Tidal.Chronicles.Histogram

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Chronicles
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open Generic Transits
open scoped Classical
variable {o w : Orbit} {a : Train} {C x t d δ u v θ τ : ℝ} {J : ℕ → ℕ}
  {γ ψ F D : ℝ → ℝ} {V : ℝ → Particle.Velocity} {E B : Set ℝ} {R : ℕ → ℝ}

open Latitude
variable {A L : Bool → ℝ}


def Alternates (a : Train) (o : Orbit) (A L : Bool → ℝ) : Prop :=
  ∀ᶠ t in atTop, ∃ k : ℕ, ∃ r : ℕ → ℝ, Ordered (union o A L ∩ Ici t) r ∧
    (∀ i c, r i ∈ level o (A c) (L c) ↔ c = Polarity.side (position a k) i) ∧
    ∀ b < (2:ℝ), ∀ᶠ i in atTop,
      |joined o A L (r i)-q a.r (k+i)| ≤ exp (-(b*a.T (k+i)))

theorem Origin.interleave (e : Origin o C d a x J) (hp : ∀ c, Pole c (A c))
    (hl : ∀ c, 0 < L c) : Alternates a o A L := by
  have s := e.dual hp hl
  let r := fun i => sample a L i+d
  have hn := Stream.lists s univ
  have hm : Monotone r := fun _ _ h => add_le_add_left (hn.monotone h) _
  have ht : Tendsto r atTop atTop := tendsto_atTop_add_const_right atTop d hn.diverges
  have hs : ∀ᶠ i in atTop, ∀ j > i, r i < r j := by
    filter_upwards [strict s] with i hi j hj using add_lt_add_left (hi j hj) d
  obtain ⟨m,hx⟩ := eventually_atTop.mp (e.level_time hp hl)
  filter_upwards [truncation hm ht hs (covers s),eventually_gt_atTop (r m)] with t h₁ h₂
  let k := Timing.index r t
  have hk : m < k := (Timing.index_iff hm ht).mpr h₂
  refine ⟨k,_,h₁,?_,fun b hb =>
    (show Tendsto (fun i : ℕ => k+i) atTop atTop from tendsto_atTop_mono (fun i => Nat.le_add_left i k) tendsto_id).eventually (Stream.precise s b hb)⟩
  intro i c
  change sample a L (k+i)+d ∈ _ ↔ _
  rw [hx (k+i) (by omega) _ (localizes ..) c,position,Polarity.side_add]
  exact ⟨fun h => h.1.symm,fun h => ⟨h.symm,rfl⟩⟩

theorem polar (h : Survey o C) (hp : ∀ c, Pole c (A c)) (hl : ∀ c, 0 < L c) :
    (∃ d a x J, Origin o C d a x J ∧ Alternates a o A L) ∧
    Rates (union o A L) (joined o A L) (fun t => log (o.T t)) ∧
    GaussRecord (union o A L) (joined o A L) := by
  obtain ⟨_,_,_,_,_,e⟩ := origin h 0
  have s := e.dual hp hl
  exact ⟨⟨_,_,_,_,e,e.interleave hp hl⟩,
    fun _ _ hu hv _ hl hh => e.area s hu hv hl hh, e.eras s⟩

/-- The two polar records together can select off-axis Kasner windows. -/
theorem polar_windows (h : Survey o C) (hp : ∀ c, Pole c (A c)) (hl : ∀ c, 0 < L c) :
    ∃ l r : ℝ → ℝ, (∀ᶠ t in atTop, t ∈ union o A L → l t < t ∧ t < r t) ∧
      (∀ b, ∀ᶠ t in atTop, t ∈ union o A L → b ≤ l t) ∧
      ∀ ψ ε, Path o ψ ε →
        Response (union o A L) (joined o A L) (fun t => triple o ψ (l t) (r t)) ∧
        Visible (union o A L) (joined o A L) o ψ l r := by
  obtain ⟨d,_,a,x,J,e⟩ := origin h 0
  have s := e.dual hp hl
  refine ⟨prior a (sample a L) d,next a (sample a L) d,?_,?_,fun _ _ p' =>
    ⟨response e s p',visible e s p'⟩⟩
  swap
  · intro b
    have hi : Tendsto (Passage.incoming a) atTop atTop :=
      Passage.later tendsto_id ((Passage.bands a).mono fun _ h => h.left.1.arc)
    have hl := tendsto_atTop_add_const_right atTop d hi
    filter_upwards [covers s,eventual s ((identifies s d).and
      (hl.eventually (eventually_ge_atTop b)))] with t hc ht he
    obtain ⟨i,rfl⟩ := hc.mp he
    simp only [prior,(ht i rfl).1]
    exact (ht i rfl).2
  have hb : ∀ᶠ i in atTop,
      sample a L i ∈ Ioo (Passage.incoming a i) (Passage.outgoing a i) := by
    filter_upwards [levels a L,Passage.bands a,
      (Surge.tall a).eventually (eventually_gt_atTop (levelBound L))] with i hi hu hw
    apply enclose hu hi.1.arc
    rw [hi.2]
    exact (bounds L _).trans_lt hw
  filter_upwards [covers s,eventual s ((identifies s d).and hb)] with t hc ht he
  obtain ⟨i,rfl⟩ := hc.mp he
  obtain ⟨hr,ha,hu⟩ := ht i rfl
  rw [prior,next,hr]
  exact ⟨add_lt_add_left ha d,add_lt_add_left hu d⟩

end
end Tidal.Chronicles
