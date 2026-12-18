import Tidal.Pulse.Center

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ} {C : ℝ}
variable {x : Core s.K}

theorem compare {f g : ι → ℝ} {u v : s.K} (hf : Read s f u) (hg : Read s g v)
    (hu : u ≠ v) : ∀ᶠ i in s.u, f i < g i ↔ u < v := by
  rcases hu.lt_or_gt with h|h
  · exact (hf.lt hg h).mono fun _ hi => iff_of_true hi h
  exact (hg.lt hf h).mono fun _ hi => iff_of_false hi.not_gt h.not_gt

namespace Anchor
variable (m : Anchor s a j x)
include m

theorem live : ∀ᶠ i in s.u, 1/2 < (a i).r (j i) ↔ x.q < 2 := by
  rw [m.decision]
  exact compare (Read.one s).half m.r m.branch.symm

theorem high : ∀ᶠ i in s.u, Flux.cutLevel < (a i).r (j i) ↔ x.q^2 < 2 := by
  have hp : 0 < s.embed Flux.cutLevel := Read.nn (by unfold Flux.cutLevel; positivity)
  have he := cut_sq s
  have hn : s.embed Flux.cutLevel ≠ x.r := fun h => m.margin (h ▸ he)
  rw [Core.q,div_pow,one_pow,div_lt_iff₀ (sq_pos_of_pos m.lower),
    ← he,mul_lt_mul_iff_right₀ two_pos,sq_lt_sq₀ hp.le m.lower.le]
  exact compare (Read.const s _) m.r hn

theorem read_q : Read s (fun i => (origin (a i) (j i)).q) x.q :=
  (Read.one s).div m.r m.lower.ne'

theorem shadow (e : Epoch s a j C) :
    Read s (fun i => Shadow.q (a i).r (j i)) x.q :=
  (Read.one s).div (m.r.adjust e.error (e.control.mono fun _ hi => hi.late.shadow _)) m.lower.ne'

theorem read_k : Read s (fun i => (origin (a i) (j i)).k) x.k :=
  m.P.abs.div ((Read.two s).mul m.H) (mul_pos two_pos m.pos).ne'

theorem read_y {f : ι → ℝ} {h : s.K} (hf : Read s f h) :
    Read s (fun i => (origin (a i) (j i)).y (f i)) (x.y h) :=
  (m.P.mul hf).div ((Read.two s).mul m.H) (mul_pos two_pos m.pos).ne'

theorem read_α : Read s (fun i => (origin (a i) (j i)).α) x.α :=
  m.read_q.mul m.read_k

theorem read_β : Read s (fun i => (origin (a i) (j i)).β) x.β :=
  m.r.mul m.read_k

theorem positions :
    Read s (fun i => (origin (a i) (j i)).first) x.first ∧
    Read s (fun i => (origin (a i) (j i)).last) x.last := by
  have h := (Read.one s).add (((Read.four s).mul m.read_α).mul m.read_β)
  exact ⟨(h.sub m.read_α).div ((Read.four s).sub ((Read.two s).mul m.read_α)) m.sweep.sizes.1.ne',
    (h.sub m.read_β).div ((Read.four s).sub ((Read.two s).mul m.read_β)) m.sweep.sizes.2.ne'⟩

end Anchor

end
end Tidal.Pulse
