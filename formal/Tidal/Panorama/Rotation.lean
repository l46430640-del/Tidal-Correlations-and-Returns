import Tidal.Panorama.Frozen

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Panorama
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}

open Zoom (coords pack center)
variable (g : Rotation) (m : Taub.Profile)

theorem changes :
    |g.n 0-(replace g m).n 0| ≤ |g.m.N-m.N| ∧
    |g.D 0-(replace g m).D 0| ≤ 2*|g.m.N-m.N| := by
  have hn : g.n 0-(replace g m).n 0 = (g.m.N-m.N)*(g.c^2-g.s^2) := by
    simp only [Rotation.n,g.start.2.1,g.start.2.2,(replace g m).start.2.1,(replace g m).start.2.2]
    unfold replace
    ring
  have hd : g.D 0-(replace g m).D 0 = (2*(g.m.N-m.N))*(2*g.c*g.s) := by
    simp only [Rotation.D,g.start.2.1,g.start.2.2,(replace g m).start.2.1,(replace g m).start.2.2]
    unfold replace
    ring
  rw [hn,hd,abs_mul,abs_mul,abs_mul 2 (g.m.N-m.N),abs_of_pos (two_pos : (0:ℝ)<2)]
  constructor <;> apply mul_le_of_le_one_right (by positivity) <;> rw [abs_le] <;>
    constructor <;> linarith only [g.unit,sq_nonneg g.s,sq_nonneg g.c,sq_nonneg (g.c+g.s),
      sq_nonneg (g.c-g.s)]

theorem seed_error (hh : g.m.h = m.h) (hz : g.m.z = m.z)
    (hn : 2*|g.m.N-m.N| ≤ b) (hp : |g.m.P-m.P| ≤ b) :
    ‖g.model 0 0-(replace g m).model 0 0‖ ≤ b := by
  have hb := (abs_nonneg _).trans hp
  have hs : |g.n 0-(replace g m).n 0| ≤ b := by
    linarith only [hn,(changes g m).1,abs_nonneg (g.m.N-m.N)]
  have hd := (changes g m).2.trans hn
  rw [g.start_model,(replace g m).start_model]
  simp only [Zoom.center,pack,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
    max_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg hb).mpr ?_,hb⟩
  intro j
  have ht : (replace g m).m = m := rfl
  fin_cases j <;> simp [coords,Rotation.state,Taub.Profile.state,ht,g.m.initial.2.2.1,
    g.m.initial.2.2.2,m.initial.2.2.1,m.initial.2.2.2,hh,hz,hp,hs,hd,hb]

end
end Tidal.Panorama
