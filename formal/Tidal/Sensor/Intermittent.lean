import Tidal.Sensor.Reach
import Tidal.Sensor.Reuse
import Tidal.Sensor.Sites
import Tidal.Scan.Tail

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical Matrix

open Selection Sensor
variable {δ d C σ l c η : ℝ} {u : Flux.Base} {D : Set ℝ}

/-- The sampling gaps can grow exponentially with the source era.
The two schedules, frames and errors may all vary with amplitude. -/
theorem Family.sparse (p : Family δ d C σ l c u D) (hη : 0 < η) (B : ℝ) {β : ℝ}
    (hβ : 0 < β) (hh : β < Entropy.h) :
    ∃ L : ℕ, ∀ m ≥ L, ∀ {w x y v t b r}, p.Pairing w x y v t b r →
      ∀ U V : ℝ → Tape, (∀ ε, ε = 0 ∨ ε ∈ D →
        (U ε).Samples η B b (p.world ε).g m (fun i => ⌊exp (β*i)⌋₊) ∧
        (V ε).Samples η B (r ε) (p.world ε).g m (fun i => ⌊exp (β*i)⌋₊)) →
      Scan.Test D (fun ε => (U ε).bits) (fun ε => (V ε).bits) ∧
        ∀ ε, ε = 0 ∨ ε ∈ D → (U ε).lengths = Scan.tail m b.length ∧
          (V ε).lengths = Scan.tail m (r ε).length := by
  obtain ⟨S,hs,hx,hy⟩ := p.selection.law.controls
  obtain ⟨L,h⟩ := Sensor.reach (u 0) C p.setup.arcs.buffer hη B hs hβ hh
  refine ⟨L,?_⟩
  intro m hm w x y v t b r z U V hw
  have limits (ε) (he : ε = 0 ∨ ε ∈ D) :
      ((U ε).bits = Scan.tail m b.word ∧ (U ε).lengths = Scan.tail m b.length) ∧
      ((V ε).bits = Scan.tail m (r ε).word ∧ (V ε).lengths = Scan.tail m (r ε).length) := by
    obtain ⟨⟨hl,hg⟩,hr,hi⟩ := z.sites ε he
    exact ⟨(hw ε he).1.recovers fun j hj => h hx hl hg j (hm.trans hj),
      (hw ε he).2.recovers fun j hj => h (hy ε he) hr hi j (hm.trans hj)⟩
  refine ⟨Scan.Later.test (m := m) ?_ z.statistics z.quantitative p.selection.law.positive,
    fun ε he => ⟨(limits ε he).1.2,(limits ε he).2.2⟩⟩
  exact fun ε he => ⟨(limits ε he).1.1,(limits ε he).2.1⟩

/-- Two independently chosen sampling schedules can miss up to n
eras in succession. All estimates hold on the same amplitude set. -/
theorem Family.intermittent (p : Family δ d C σ l c u D) (hη : 0 < η) (B : ℝ) (n : ℕ) :
    ∃ L : ℕ, ∀ m ≥ L, ∀ {w x y v t b r}, p.Pairing w x y v t b r →
      ∀ U V : ℝ → Tape, (∀ ε, ε = 0 ∨ ε ∈ D →
        (U ε).Covers η B b (p.world ε).g m n ∧
        (V ε).Covers η B (r ε) (p.world ε).g m n) →
      Scan.Test D (fun ε => (U ε).bits) (fun ε => (V ε).bits) ∧
        ∀ ε, ε = 0 ∨ ε ∈ D → (U ε).lengths = Scan.tail m b.length ∧
          (V ε).lengths = Scan.tail m (r ε).length := by
  have hh : 1 < Entropy.h := by linarith only [Watch.Horizon.speed,log_three_gt_d9]
  obtain ⟨L,hL⟩ := p.sparse hη B one_pos hh
  refine ⟨max n L,?_⟩
  intro m hm w x y v t b r z U V hw
  have hl (j : ℕ) (hj : m ≤ j) : n ≤ ⌊exp (1*j)⌋₊ := by
    rw [one_mul]
    apply Nat.le_floor
    exact (Nat.cast_le.mpr (((le_max_left ..).trans hm).trans hj)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  exact hL m ((le_max_right ..).trans hm) z U V fun ε he =>
    ⟨(hw ε he).1.samples hl,(hw ε he).2.samples hl⟩

end
end Tidal.Letter
