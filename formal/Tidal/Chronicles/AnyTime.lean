import Tidal.Chronicles.Ensuing

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Chronicles
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open Generic Transits
open scoped Classical
variable {o w : Orbit} {a : Train} {C x t d δ u v θ τ : ℝ} {J : ℕ → ℕ}
  {γ ψ F D : ℝ → ℝ} {V : ℝ → Particle.Velocity} {E B : Set ℝ} {R : ℕ → ℝ}

/-- Retain exactly the physical passages read below two, in order.
Each sampling interval ends at the first completion after that passage.
The choice in each closed interval can depend on the entire motion. -/
def Positioned (o : Orbit) (γ : ℝ → ℝ) (E : Set ℝ) (F : ℝ → ℝ) :=
  ∀ᶠ t in atTop, ∃ R S : ℕ → ℝ, Ordered (E ∩ Ici t) R ∧
    (∀ n, interval o γ (R n) (S n) ∧ S n < R (n+1)) ∧
    ∀ L : ℕ → ℝ, (∀ n, L n ∈ Icc (R n) (S n)) → Gauss (fun n => F (L n)-1)

theorem attach {r s : ℕ → ℝ} (hm : Monotone r) (hd : Tendsto r atTop atTop)
    (he : ∀ᶠ t in atTop, Ordered (E ∩ Ici t) (fun n => r (Timing.index r t+n)))
    (hg : ∀ᶠ k in atTop, interval o γ (r k) (s k) ∧ s k < r (k+1))
    (hp : ∀ m : ℕ, ∀ L : ℕ → ℝ, (∀ n, L n ∈ Icc (r (m+n)) (s (m+n))) →
      Gauss (fun n => F (L n)-1)) : Positioned o γ E F := by
  unfold Positioned
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  filter_upwards [he,eventually_gt_atTop (r N)] with t ht hu
  let m := Timing.index r t
  have h : N < m := (Timing.index_iff hm hd).mpr hu
  refine ⟨fun n => r (m+n),fun n => s (m+n),ht,?_,hp m⟩
  exact fun n => hN (m+n) (h.le.trans (Nat.le_add_right ..))

theorem timing (e : Origin o C d a x J) (p : Path o γ δ)
    (hv : ∀ᶠ t in atTop, (V t).unit)
    (hs : Latitude.Lists a (hit a (shift d γ) false) (fun i => i ∈ range J) (since d E)) :
    Positioned o γ E (Device.curvature.value o γ V) := by
  let r := hit a (shift d γ) false
  have hu : Monotone (dates r J d) := fun _ _ hi =>
    add_le_add_left (hs.monotone (e.chain.increasing.monotone hi)) _
  have hb : Tendsto (dates r J d) atTop atTop :=
    tendsto_atTop_add_const_right atTop d (hs.diverges.comp e.chain.increasing.tendsto_atTop)
  exact attach hu hb (ordered hs e.chain.increasing) (e.ensuing p) (fun m _ => e.delay p hv m)

theorem since_samples (d : ℝ) (E B : Set ℝ) (F : ℝ → ℝ) :
    since d (samples E F B) = samples (since d E) (shift d F) B := rfl

theorem retained_list (e : Origin o C d a x J) (p : Path o γ δ)
    (hv : ∀ᶠ t in atTop, (V t).unit) :
    Latitude.Lists a (hit a (shift d γ) false) (fun i => i ∈ range J)
      (since d (samples (Device.curvature.events o γ) (Device.curvature.value o γ V) (Iio 2))) := by
  have hl := Stream.retained (e.stream p hv .curvature) e.chain e.control
  rw [since_samples]
  simpa only [Device.times] using hl

theorem any_time (h : Survey o C) (p : Path o γ δ) (hv : ∀ᶠ t in atTop, (V t).unit) :
    Positioned o γ (samples (Device.curvature.events o γ) (Device.curvature.value o γ V) (Iio 2))
      (Device.curvature.value o γ V) := by
  obtain ⟨_,_,_,_,_,e⟩ := origin h 0
  exact timing e p hv (retained_list e p hv)

end
end Tidal.Chronicles
