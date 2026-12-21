import Tidal.Bounds.Last
import Tidal.Bounds.Late
import Tidal.Jets.Taylor
import Tidal.Disk.Reality

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bounds
noncomputable section
open scoped NNReal

variable {α β : Type*} {s : Scale α} {t : Scale β} {i : α}
  {a b : ℝ}
open Jets
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {u v : α → ℂ × P → ℂ}
variable {c f : α → ℕ → ℂ × P → ℂ} {m i n : ℕ}

theorem taylor_bound (hc : ∀ k < m, Tame s (fun i => c i k)) :
    Tame s (fun i => taylor m (c i)) := by
  induction m generalizing c with
  | zero => exact Tame.const s 0
  | succ m ih =>
    simp only [taylor]
    exact (hc _ (by omega)).extend
      (ih (c := fun i k => c i (k+1)) (fun k hk => hc _ (by omega)))

theorem taylor_jets (hc : ∀ k < m, Tame s (fun i => c i k)) :
    ∀ᶠ z in (s.space P).l, ∀ k < m,
      (D (axis P))^[k] (taylor m (c z.1)) (0,z.2) = c z.1 k (0,z.2) := by
  have h : ∀ᶠ z in (s.space P).l, ∀ k < m, Local (0,z.2) (c z.1 k) :=
    (eventually_all_finite (finite_Iio m)).mpr fun k hk =>
      (line_over s P).tends.eventually (hc k hk).localFn
  exact h.mono fun _ hz => (taylor_spec hz).2

variable {ι : Type*} [Fintype ι]

/-- Each entry of the jet is varied by its own complex parameter. -/
def varied (d : ι → ℂ) (k : ι) (z : ℂ × (ι → ℂ)) := d k + z.2 k

theorem Bounded.component {d : α → ι → ℂ} (hd : Bounded s d) (k : ι) :
    Bounded s (fun i => d i k) := by
  obtain ⟨b,hb⟩ := hd
  exact ⟨b,hb.mono fun i hi => (norm_le_pi_norm (d i) k).trans hi⟩

theorem varied_bound {d : α → ι → ℂ} (hd : Bounded s d) (k : ι) :
    Tame s (fun i => varied (d i) k) := by
  have hc := Tame.fixed (ℂ × (ι → ℂ))
    (hd.component k)
  refine hc.add (g := fun _ z => z.2 k) ?_
  refine ⟨.of_forall fun z => ?_, 0, ?_⟩
  · exact (ContinuousLinearMap.proj (R := ℂ) k (φ := fun _ => ℂ)).differentiableAt.comp
      z.2 differentiableAt_snd
  · filter_upwards [s.small (ℂ × (ι → ℂ)) 0] with z hz
    exact (norm_le_pi_norm z.2.2 k).trans ((norm_snd_le z.2).trans hz.le)

omit [Fintype ι] in
theorem varied_real {d : ι → ℂ} (hd : Disk.IsReal d) (k : ι) :
    RealOn {p | Disk.IsReal p} (varied d k) := fun z _ hp => by
  rw [varied,Complex.add_im,hd,hp k,zero_add]

def polynomial (m : ℕ) (d : ι → ℂ) (k : ℕ → ι) := taylor m (fun j => varied d (k j))

theorem polynomial_family {d : α → ι → ℂ} (hd : Bounded s d) (m : ℕ) (k : ℕ → ι) :
    Tame s (fun i => polynomial m (d i) k) ∧
    (∀ᶠ z in (s.space (ι → ℂ)).l, ∀ j < m, (D (axis (ι → ℂ)))^[j]
      (polynomial m (d z.1) k) (0,z.2) = d z.1 (k j) + z.2 (k j)) ∧
    ∀ i, Disk.IsReal (d i) → RealOn {p | Disk.IsReal p} (polynomial m (d i) k) := by
  have h : ∀ j < m, Tame s (fun i => varied (d i) (k j)) := fun j _ => varied_bound hd _
  refine ⟨taylor_bound (c := fun i j => varied (d i) (k j)) h,
    taylor_jets (c := fun i j => varied (d i) (k j)) h, fun i hi => ?_⟩
  exact taylor_real (c := fun j => varied (d i) (k j)) fun _ _ => varied_real hi _

end
end Tidal.Bounds
