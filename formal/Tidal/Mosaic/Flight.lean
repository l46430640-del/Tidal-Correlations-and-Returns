import Tidal.Mosaic.Refuge
import Tidal.Impulse.Arrival

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Mosaic
noncomputable section
open scoped NNReal

open Real Collar Quadrature Reduced
open scoped ContDiff ENat
variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {i j : ι}
  {P r x y A B E C s t u κ c θ : ℝ} {d e : Piece} {f : ι → Piece}
  {G g : World} {w : ι → World} {o : Turn.Orbit} {k : ℕ} {R V : ℝ → ℝ}
open Horizon Landing Regularity
variable {l h q ε δ : ℝ} {K J : Set ℝ}
variable {Z : ι → Option (Set ℝ)} {U : ι → Set ℝ} {T : ι → ℝ} {S : Set Launch} {D : ℝ}
open Pilot
variable {m : Charge} {p : Plane} {n : ℤ} {α : Plane → Plane} {L : Set Plane} {M : ℝ}
namespace Batch
variable (H : Batch o κ c θ P s r δ R a b Z g G w T U)

def probe (hm : 0 < m.twist) (α : Plane → Plane) (i : ι) :=
  Impulse.observe (model (H.joined.pieces i) H.joined.room.period hm) o κ s (T i) α

def misses (hm : 0 < m.twist) (α : Plane → Plane) (L : Set Plane) :=
  ⋃ i, miss P (Icc (a i) (b i) \ U i) (H.probe hm α i) L

include H
theorem lost (hl : Impulse.Limit o κ c M) (hm : Impulse.Fixed m M)
    (hα : Lift P α) (hb : ∀ x ∈ L, |α x 1| ≤ B) :
    volume (H.misses hm.twist α L) ≤
      (∑ i, volume (Icc (a i) (b i) \ U i)) * ENNReal.ofReal (2*Impulse.box M B) := by
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  cases hi : Z i with
  | none =>
    rw [(H.retained hi).2.2,sdiff_self]
    simp [miss,lands]
  | some J =>
    have hh := H.changed hi
    exact Impulse.area_lost _ rfl hl hm (H.joined.pieces i) hh.strip le_rfl H.time
      hh.later.le hα hb _

theorem deleted (i : ι) :
    volume (Icc (a i) (b i) \ U i) ≤ ENNReal.ofReal δ := by
  cases hi : Z i with
  | none => rw [(H.retained hi).2.2,sdiff_self,measure_empty]; exact bot_le
  | some J =>
    have hf : volume (Icc (a i) (b i) \ U i) ≠ ⊤ :=
      ((measure_mono sdiff_subset).trans_lt (measure_Icc_lt_top ..)).ne
    exact (ENNReal.le_ofReal_iff_toReal_le hf H.loss.le).mpr (H.changed hi).cost

theorem lands_at (hi : Z i = some J) (hm : 0 < m.twist)
    (hx : α p 0+n • P ∈ Icc (a i+2*r) (b i-2*r)) (hc : p ∈ Pilot.cell P 0) (hp : p ∈ L)
    (he : p ∉ H.misses hm α L) :
    track H.joined.result H.joined.room.period hm (clock o κ s) (α p)
      (clock o κ (T i)) 0+n • P ∈ U i := by
  have hz := H.changed hi
  have ht := time_mono H.time hz.later.le κ
  let q := α p + jump P n
  have h₀ : q 0 ∈ Icc (a i+2*R (clock o κ s)) (b i-2*R (clock o κ s)) :=
    ⟨by change _ ≤ α p 0+n • P; linarith only [hx.1,H.short],
      by change α p 0+n • P ≤ _; linarith only [hx.2,H.short]⟩
  have h₁ : q 0 ∈ Icc (a i) (b i) :=
    ⟨by linarith only [h₀.1,H.left.pos (clock o κ s)],by linarith only [h₀.2,H.left.pos (clock o κ s)]⟩
  have hr : 2*(2*R (clock o κ s)) ≤ 4*r := by linarith only [H.short]
  have hu := H.joined.covered (H.left.scale two_pos) hm (H.speed hz) hr ht (p := q) h₀
  have hd := (H.joined.observer (H.left.scale two_pos) hm (H.speed hz) hr
    (p := q) h₁).2 (right_mem_Icc.mpr ht)
  unfold q track at hu hd
  rw [Pilot.System.deck _ ht] at hu
  rw [Pilot.System.deck _ ht,Pilot.System.deck _ ht] at hd
  by_contra h
  apply he
  refine mem_iUnion.mpr ⟨i,hc,hp,n,?_⟩
  have hx' := congrFun hd 0
  exact (congrArg (fun x => x ∈ Icc (a i) (b i) \ U i) hx').mp ⟨hu,h⟩

theorem keeps (hi : Z i = none) (hm : 0 < m.twist)
    (hx : p 0+n • P ∈ Icc (a i) (b i)) (ht : clock o κ s ≤ u) :
    (g.record u).Germ (G.record u)
      (track H.joined.result H.joined.room.period hm (clock o κ s) p u 0+n • P) := by
  have hv : ∀ t ∈ Icc (clock o κ s) u, ∀ y, AreaWave.a (w i).v (t,y) ≤ rays g t := by
    rw [(H.retained hi).1]
    exact fun _ ht y => (H.radial.speed_eq ((time_mono le_rfl H.time _).trans ht.1) y).le
  have hh := (H.joined.observer H.left hm hv
    (by linarith only [H.short,H.joined.room.margin]) (p := p+jump P n) hx).1
    u (right_mem_Icc.mpr ht)
  unfold track at hh
  rw [Pilot.System.deck _ ht,(H.retained hi).1] at hh
  exact hh

end Batch

end
end Tidal.Mosaic
