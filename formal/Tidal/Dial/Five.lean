import Tidal.Dial.Photo
import Tidal.Scan.Clock

open Set Filter Topology Real
namespace Tidal.Letter.Five
noncomputable section
open Tides Spectral
open scoped Classical

/-! The two norms and three sorted root moduli determine the whole
readout, even when the report is neither symmetric nor trace free. -/

structure Output where
  phase : ℝ
  clearance : ℝ
  universal : ℝ
  rapid : ℝ
  duration : ℝ
  delay : ℝ

def result (N : Mat) : Output :=
  ⟨Dial.q N-1,Cost.clearance N,effort N,fromGaps N,Dial.time N,Letter.wait N⟩

-- In the order of the Letter, with the root moduli sorted increasingly.
def read (a b u v w : ℝ) : Output :=
  let q := w/u
  let gaps := (w^2-v^2)^2 + (v^2-u^2)^2 + (w^2-u^2)^2
  let d := √(gaps/(a^2 + √((a^2)^2-2*gaps)))
  let Y := log d/2
  let total := u^2+w^2
  let α := 1-b^2/(a^2*total)
  let β := v^2/total
  let r := u^2*w^2/total^2
  let y := (1+4*r-β)/(4-2*β)
  let t := if 2*total ≤ a^2 then
      √(√(4*r*(1-2*y)*(2*β+3*α-1)/a^2)) * ((1+α+2*y)/((1+α)^2-4*r))
    else √(√(r*(1-2*y)/total))*Rest.integral (Instant.κ q) (y/Instant.κ q)
  ⟨q-1,d,Y/(log Y)^4,2*Y-(log Y)^2,t,Span.target q t⟩

/-- Equality of all output fields for any admissible ordering, ties included.
In particular, the use of J in Dial.middle does not require its phase. -/
theorem factor (N : Mat) (hq : 1 < Dial.q N)
    {u v w : ℂ} (hs : Sorted (Dial.I N) (Dial.J N) v u w) :
    read (Optics.weight N) (Optics.weight (N^2)) ‖u‖ ‖v‖ ‖w‖ = result N := by
  obtain ⟨hu,hw⟩ := Dial.ordered hs
  have hp : 0 < ‖u‖ := by
    apply norm_pos_iff.mpr
    rintro rfl
    norm_num [Dial.q,hu] at hq
  have hr := hp.trans_le (hs.lower.trans hs.upper)
  have hm : Dial.middle N = ‖v‖^2 := by
    rw [Dial.middle,hu,hw,← hs.prod,norm_mul,norm_mul]
    field_simp
  have h : Dial.q N = ‖w‖ / ‖u‖ := by
    rw [Dial.q,hw,hu,← div_pow,sqrt_sq (by positivity)]
  rw [result,← distance_eq N hq]
  simp only [read,Letter.wait,effort,Tilt.reserve,level,fromGaps,Snapshot.budget,
    distance,gapSum,Dial.time,Dial.fast,Dial.clock,Dial.width,Dial.rate,Dial.length,
    Dial.tilt,Dial.position,Dial.fraction,Dial.axis,Dial.radius,Dial.total,
    hu,hw,hm,h,Precision.square]

/-- Every late noisy observation in the closed band admits the five
inputs, and any such five give the same clock and both forecast budgets. -/
theorem observed {A C x : ℝ} {b : Logbook A C x} {g : Weaver.Metric} (p : Actual g b) (B : ℝ) :
    ∀ᶠ i in atTop, ∀ (f : Axes b) τ, τ ∈ b.windowAt i →
      ∀ N, Optics.weight (f.weyl g τ-N) ≤ B →
        (∃ u v w, Sorted (Dial.I N) (Dial.J N) v u w) ∧
        ∀ u v w, Sorted (Dial.I N) (Dial.J N) v u w →
          read (Optics.weight N) (Optics.weight (N^2)) ‖u‖ ‖v‖ ‖w‖ = result N := by
  filter_upwards [p.measured_time 0 B one_pos] with i hi f τ ht N hN
  obtain ⟨v,u,w,hs⟩ := sorted (Dial.I N) (Dial.J N)
  exact ⟨⟨u,v,w,hs⟩,fun _ _ _ he => factor N (hi f τ ht N hN).1.1.range.1 he⟩

end
end Tidal.Letter.Five
