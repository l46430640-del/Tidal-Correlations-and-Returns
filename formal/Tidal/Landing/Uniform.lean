import Tidal.Landing.Chosen

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Landing
noncomputable section
open scoped NNReal

open Real Turn Shadow Takeoff Realize
variable {α β : Type*} {s : Bounds.Scale α} {t : Bounds.Scale β}
  {A d n g σ : α → ℝ} {V L J : Set ℝ} {o : Orbit} {C κ ν q δ G : ℝ} {m : ℕ}

theorem transfer (h : Departure s A d n g σ ν V m δ G)
    {p : β → α} (hp : Bounds.Over s t p) :
    Departure t (A ∘ p) (d ∘ p) (n ∘ p) (g ∘ p) (σ ∘ p) ν V m δ G :=
  ⟨h.positive,h.even,h.frequency,h.margin,h.small,h.late.pull hp,
    h.size.pull hp,h.twist.pull hp,h.density.pull hp,h.lower.pull hp,hp.tends.eventually h.leg,
    ⟨h.window.compact,h.window.tends.comp hp.tends⟩,h.speeds⟩

def original (o : Orbit) (ν t θ : ℝ) := circle ν (o.s t) (o.p t) (o.n t) θ
def potential (o : Orbit) (ν c t θ : ℝ) := c + (2*o.h t - o.p t*cos θ)/ν

/-- The whole interval lands in J and the matched jets are those
of the original orbit at its specified spatial center. -/
def Local (o : Orbit) (κ ν c : ℝ) (m : ℕ) (δ : ℝ) (J : Set ℝ) (k : ℕ)
    (u θ r C ε : ℝ) (w : LocalWave.Wave) : Prop :=
  ∃ q N B,
    Result (encode m (original o ν u θ) (twist o u)) (clock o κ u) (potential o ν c u θ)
      r C δ ε k w q N B ∧ RegularOn (clock o κ u) r w ∧ ∀ x ∈ interval r, q x ∈ J

variable {y τ : ℕ → ℝ} {b : Bounds.Scale ℕ}

theorem Chosen.uniform (h : Chosen o κ ν m q y τ b)
    (hl : IsCompact L) (hp : ∀ θ ∈ L, sin θ ≠ 0) (ho : IsOpen J) (hj : q ∈ J)
    (c : ℝ) (k : ℕ) :
    ∃ R, 0 < R ∧ ∀ᶠ l in atTop, ∀ θ ∈ L, ∃ w,
      Local o κ ν c m (margin q) J k (y l) θ (b.size (-R) l) (b.size R l) (b.size (-1) l) w := by
  have he := transfer h.data (Strip.base_over b fun _ => L)
  have ha : ∀ᶠ z in (Strip.clock b fun _ => L).l, z.2 ∈ L :=
    Strip.during.mpr (.of_forall fun _ _ hz => hz)
  have ht : ∀ v ∈ ({endSpeed m q} : Set ℝ), (v-m)/2 ∈ J := by
    rintro v (rfl : v = endSpeed m q)
    rwa [show (endSpeed m q - m)/2 = q by unfold endSpeed; ring]
  obtain ⟨R,hR,hw⟩ := he.select hl hp ha ho ht
    (fun z => potential o ν c (y z.1) z.2) k
  have hu := Strip.during.mp hw
  rw [h.index] at hu
  refine ⟨R,hR,?_⟩
  filter_upwards [hu,h.actual] with l hv hm θ hθ
  unfold Local original
  rw [hm.2.1,hm.2.2]
  exact hv θ hθ

theorem prescribe (h : Generic.Survey o C) (hm : 4 ≤ m) (he : Even m)
    (hq : 1 < q) (hv : ν ≠ 0) (κ : ℝ) :
    ∃ y τ b, Chosen o κ ν m q y τ b ∧
      ∀ L : Set ℝ, IsCompact L → (∀ θ ∈ L, sin θ ≠ 0) →
      ∀ J : Set ℝ, IsOpen J → q ∈ J → ∀ c k, ∃ R, 0 < R ∧ ∀ᶠ l in atTop, ∀ θ ∈ L, ∃ w,
        Local o κ ν c m (margin q) J k (y l) θ
          (b.size (-R) l) (b.size R l) (b.size (-1) l) w := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hs⟩ := choose h hm he hq hv κ
  exact ⟨_,_,_,hs,fun _ hl hp _ ho hj => hs.uniform hl hp ho hj⟩

end
end Tidal.Landing
