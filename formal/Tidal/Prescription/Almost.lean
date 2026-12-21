import Tidal.Prescription.Trial

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prescription
noncomputable section
open scoped NNReal

open Real Mosaic
open scoped ENNReal
variable {P x y z κ θ ε w r d : ℝ} {f : ℝ → ℝ} {S U K J : Set ℝ} {e : ℝ≥0∞}
  {N : ℕ} {i j : Fin N}
variable {u : Option (Set ℝ)} {q : ℝ} {a b : Fin N → ℝ} {Z : Fin N → Option (Set ℝ)}
open Quadrature Reduced Pilot Island Landing
variable {g G : World} {W : Fin N → World} {D : Fin N → Set ℝ} {T : Fin N → ℝ}
  {o : Turn.Orbit} {s c δ B M A : ℝ} {R : ℝ → ℝ} {m : Charge} {p : Plane}
  {α : Plane → Plane} {β : ℝ → Plane} {n : ℤ} {L : Set Plane}
open Regularity
variable {μ : Plane} {Ξ E Λ C : ℝ} {F : Set ℝ} {k : ℕ}
variable {v : ℝ → ℝ} {l : ℕ → ℝ} {X Y : ℕ → World}
  {α₀ : ℕ → ℝ → ℝ} {E₀ : ℕ → Set ℝ}

def tol (n : ℕ) := (1/2 : ℝ)^n
def size (P : ℝ) (n : ℕ) := max P (n:ℝ)

theorem tol_pos (n : ℕ) : 0 < tol n := by unfold tol; positivity
theorem tol_sum : Summable tol := summable_geometric_of_lt_one (by norm_num) (by norm_num)
theorem tol_zero : Tendsto tol atTop (𝓝 0) := tol_sum.tendsto_atTop_zero

theorem late (P x : ℝ) : ∀ᶠ n in atTop, x ≤ size P n :=
  (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)).mono fun _ hx =>
    hx.trans (le_max_right ..)

/-- The total launch measure can be infinite. No measurability of
the exceptional sets or of the selected sequence is required. -/
theorem rare {X : Type*} [MeasurableSpace X] {ν : Measure X} {V : ℕ → Set X}
    (h : ∀ n, ν (V n) ≤ ENNReal.ofReal (tol n)) :
    ∀ᵐ p ∂ν, ∀ᶠ n in atTop, p ∉ V n := by
  apply ae_eventually_notMem
  apply ne_of_lt
  apply (ENNReal.tsum_le_tsum h).trans_lt
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (tol_pos _).le) tol_sum]
  exact ENNReal.ofReal_lt_top

theorem tends (h : ∀ᶠ n in atTop, |l n-q| < tol n) : Tendsto l atTop (𝓝 q) :=
  Metric.tendsto_nhds.mpr fun _ hε =>
    (h.and (tol_zero.eventually (gt_mem_nhds hε))).mono fun _ hh => by
      rw [Real.dist_eq]; exact hh.1.trans hh.2

theorem normals {f : ℝ → ℝ}
    (h : ∀ n, volume {x ∈ Ico (0:ℝ) P | ¬Successful (X n) (Y n) (E₀ n) x (f x) (tol n)} ≤
      ENNReal.ofReal (tol n)) :
    ∀ᵐ x ∂volume, x ∈ Ico 0 P →
      ((f x = 0 ∧ ∀ᶠ n in atTop, Tail (X n) (Y n) (fun _ => x)) ∨
      (1 ≤ f x ∧ (∀ᶠ n in atTop, x ∈ E₀ n) ∧
        Tendsto (fun n => parameter (Y n) x) atTop (𝓝 (f x)))) := by
  filter_upwards [rare h] with x hx hcell
  have he : ∀ᶠ n in atTop, Successful (X n) (Y n) (E₀ n) x (f x) (tol n) :=
    hx.mono fun _ hn => of_not_not (fun hbad => hn ⟨hcell,hbad⟩)
  by_cases hu : f x = 0
  · refine .inl ⟨hu,he.mono fun n hn => ?_⟩
    exact (hn.resolve_right (fun h => by linarith only [hu,h.1])).2.self_of_nhds
  have ht := he.mono fun _ hn => hn.resolve_left (fun h => hu h.1)
  exact .inr ⟨ht.exists.choose_spec.1,ht.mono fun _ hh => hh.2.1,tends (ht.mono fun _ hh => hh.2.2)⟩

end
end Tidal.Prescription
