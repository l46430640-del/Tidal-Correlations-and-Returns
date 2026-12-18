import Tidal.Matrix.Cross

open Set Filter Topology Real
namespace Tidal.Tides
noncomputable section
open Turn Tidal.Frame Residue Pencil
open scoped Classical

variable {ι : Type} {s : Scale ι} {r : ι → Polar} {n H D P h z q k a b : s.K}

namespace Sample
variable (m : Sample s r n H D P h z) (e : Sweep H P q k a b)
include m e

theorem invariant_read :
    CRead s (fun i => S (r i)) (Pencil.S (mu a b (point H P h z))) ∧
    ∀ᶠ i in s.u, quad (data (r i)) ≠ 0 := by
  obtain ⟨hi,_,hs,_,hn⟩ := m.tide e (v := fun _ => 0) (.of_forall fun i => by norm_num)
  exact ⟨hs,hi.nonzero hn⟩

theorem read_signal (hz : z ≠ 0) :
    let y := (point H P h z).re
    ∃ c > 0, Read s (fun i => signal (r i)) (c*(y-center a b a)*(center a b b-y)) := by
  obtain ⟨c,hc,he⟩ := e.factor m.unit_sq hz
  exact ⟨c,hc,he ▸ ((m.rP.mul m.rz).mul (m.invariant_read e).1.im)⟩

theorem event_inside (hq : q ≠ 2) (he : ∀ᶠ i in s.u, event (r i)) : z ≠ 0 := by
  intro hz
  obtain ⟨hl,hr⟩ := e.border m.unit_sq hq hz
  have hs := (m.invariant_read e).1.re
  obtain ⟨i,hi,h1,h2⟩ := (he.and ((hs.positive hl).and (hs.lt (Read.one s) hr))).exists
  exact hi.elim (fun h => h.2.not_ge h1.le) (fun h => h.2.not_ge h2.le)

theorem classify {v : ι → ℝ} (hv : ∀ᶠ i in s.u, |v i| ≤ 1)
    (hq : q ≠ 2) (hz : z ≠ 0) (hs : ∀ᶠ i in s.u, (S (r i)).im = 0) :
    let y := (point H P h z).re
    (y = center a b a ∧ Read s (fun i => (S (r i)).re) (hit (q^2)) ∧
      ∀ᶠ i in s.u, passage (r i) ∧ 0 < slope (r i) (v i)) ∨
    (y = center a b b ∧ q < 2 ∧ Read s (fun i => (S (r i)).re) (era (q^2)) ∧
      ∀ᶠ i in s.u, finish (r i) ∧ slope (r i) (v i) < 0) := by
  obtain ⟨_,_,hf,hd,_⟩ := m.tide e hv
  have h₀ := hf.im.eq (Read.zero s) hs
  have hu : 2*cx H*cx P ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero ((map_ne_zero _).mpr e.pos.ne')) ((map_ne_zero _).mpr e.nz)
  have hvel := (m.rP.mul m.rz).mul hd.im
  have ho : 1 < q^2 := one_lt_pow₀ e.ordered (by norm_num)
  rcases e.crossing m.unit_sq hz hq h₀ _ hu with ⟨hy,he,hd⟩|⟨hy,he,hd,ht⟩
  · rw [he] at hf
    refine .inl ⟨hy,hf.re,?_⟩
    filter_upwards [hs,hf.re.lt (Read.zero s) (hit_neg ho),hvel.positive hd] with i hi hp hvel
    exact ⟨⟨hi,hp⟩,hvel⟩
  rw [he] at hf
  refine .inr ⟨hy,ht,hf.re,?_⟩
  filter_upwards [hs,(Read.one s).lt hf.re (era_gt ho (e.half.mpr ht)),
    hvel.lt (Read.zero s) hd] with i hi hp hvel
  exact ⟨⟨hi,hp⟩,hvel⟩

end Sample

end
end Tidal.Tides
