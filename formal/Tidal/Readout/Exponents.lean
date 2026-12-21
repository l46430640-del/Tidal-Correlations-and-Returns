import Tidal.Readout.Rules
import Tidal.Readout.Scale

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Readout
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Letter Optics Cost BianchiIX Entropy Watch Crossover
open scoped Classical
variable {K B T Y Z z c m l A C x : ℝ} {i : ℕ} {W N : Mat}
  {b : Logbook A C x} {g : Weaver.Metric} {a : ℂ} {M L τ U : ℕ → ℝ} {P : ℕ → Mat}

variable {d : ℝ}

theorem relative_margin (hl : Tendsto (fun i => L i/b.area i) atTop (𝓝 d)) :
    Tendsto (fun i => amount b.area L i/b.area i) atTop (𝓝 (2-d)) := by
  apply (hl.const_sub 2).congr'
  filter_upwards [b.area_top.eventually (eventually_gt_atTop 0)] with i hi
  rw [amount,sub_div,mul_div_cancel_right₀ _ hi.ne']

theorem room_of_lt (hl : Tendsto (fun i => L i/b.area i) atTop (𝓝 d)) (hd : d < 2) :
    b.Within L := by
  intro D hD
  have he := sub_pos.mpr hd
  filter_upwards [(relative_margin hl).eventually_const_lt (half_lt_self he),
    b.area_top.eventually (Selection.log_dominated 1 (D/((2-d)/2))),
    b.area_top.eventually (eventually_gt_atTop 0)] with i hi hu hp
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ (half_pos he)] at hu
  rw [lt_div_iff₀ hp,amount] at hi
  linarith only [hi,hu]

theorem Lengths.law (h₀ : Lengths b τ L P M)
    (hl : Tendsto (fun i => L i/b.area i) atTop (𝓝 d)) (hd : d < 2) :
    Tendsto (fun i => common Watch.future (phase P i) (exp (-M i))/b.area i)
      atTop (𝓝 ((2-d)/h)) ∧
    Tendsto (fun i => common digit (phase P i) (exp (-M i))/b.area i)
      atTop (𝓝 ((2-d)/h)) := by
  have ht := (room_iff.mpr (room_of_lt hl hd)).top
  have aux {V : ℕ → ℝ} (hV : Tendsto (fun i => V i/amount b.area L i) atTop (𝓝 (1/h))) :
      Tendsto (fun i => V i/b.area i) atTop (𝓝 ((2-d)/h)) := by
    have hh := hV.mul (relative_margin hl)
    rw [show 1/h*(2-d) = (2-d)/h by ring] at hh
    apply hh.congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi using div_mul_div_cancel₀ hi.ne'
  exact ⟨aux h₀.bits,aux h₀.counts⟩

end
end Tidal.Readout
