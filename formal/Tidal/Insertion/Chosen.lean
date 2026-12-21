import Tidal.Insertion.Coat
import Tidal.Insertion.Overlay
import Tidal.Insertion.Scale

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Insertion
noncomputable section
open scoped NNReal

open Real Quadrature Reduced
open scoped ContDiff ENat
variable {g G W : World} {P L t A B E c x y z r d ε F κ θ : ℝ} {o : Turn.Orbit}
  {k j : ℕ} {p : Weaver.Point} {m : Pilot.Charge} {u v : Collar.Piece}
open Homogeneous
variable {w : Turn.State} {ν : ℝ}
open Landing Horizon Regularity
variable {C a b D H δ : ℝ} {R : ℝ → ℝ} {V : World}
/-- The three fields on the radial side of the insertion are normalized.
Only their restriction to the chosen arc, with the dilation restored,
is used in the universe of period P. -/
structure Chosen (P E d r ε : ℝ) (k : ℕ) (g : World) (o : Turn.Orbit)
    (κ c L F D : ℝ) (W : World) (R : ℝ → ℝ) : Prop where
  survey : Generic.Survey o D
  radial : Radial o κ c 0 L W
  start : clock o κ o.a = E
  long : P < L
  angle : ∀ x ∈ Ioo 0 P, sin (0+exp κ*x) ≠ 0
  budget : Remaining R (rays W)
  small : R E ≤ r
  fits : Accurate k ε E P (patch g E P d (data o (exp κ) 0)) g
  match_at : ∀ x ∈ Ioo d (P-d),
    (patch g E P d (data o (exp κ) 0)).Germ ((act F W).record E) x

theorem envelope (h : Branch P g) :
    ∃ a b C : ℝ, 0 < a ∧ 0 < b ∧ b ≤ 1 ∧ 4*C*b ≤ a^2 ∧
      ∀ t, 2*a < momentum g t ∧ energy g t < C := by
  let a := momentum g 0/4
  let C := energy g 0 + 1
  have hp := h.p_pos 0
  have hh := strict g 0
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < 4*C := by unfold C; linarith
  refine ⟨a,min 1 (a^2/(4*C)),C,ha,lt_min one_pos (div_pos (by positivity) hc),
    min_le_left ..,?_,fun t => ?_⟩
  · rw [mul_comm,← le_div_iff₀ hc]
    exact min_le_right ..
  rw [h.H_eq t 0,h.p_eq t 0]
  unfold a C; constructor <;> linarith

theorem align {w : ℕ → Turn.Orbit}
    (ht : Tendsto (fun k => (w k).T 0) atTop atTop)
    (hd : Tendsto (fun k => LongWave.crossData (Turn.State.chart (w k) 0)) atTop
      (𝓝 (origin g E))) :
    Tendsto (fun k => data (w k) (exp (LongWave.offset (w k) E)) 0) atTop (𝓝 (origin g E)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact LongWave.wide ht E
  · exact tendsto_const_nhds
  · exact tendsto_pi_nhds.mp hd 2
  · exact tendsto_pi_nhds.mp hd 3
  exact tendsto_pi_nhds.mp hd 4

theorem choose (h : Branch P g) (hp : 0 < P) (hd : 0 < d) (he : 0 < ε)
    (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ 1) (hc : 4*C*b ≤ a^2)
    (hw : 2*a < momentum g E) (hH : energy g E < C) (hr : 2*exp (-E)/b ≤ r) (k : ℕ) :
    ∃ o κ c L F D W R, Chosen P E d r ε k g o κ c L F D W R := by
  obtain ⟨w,D,hD,hs,hh,ht,hx⟩ := LongWave.sequence (y := origin g E) rfl rfl hw ha hb hb'
    ((value g E).trans_lt hH) hc
  have hu := approach h (align ht hx) he k d
  have hz := (LongWave.wide ht E).eventually (gt_mem_nhds (div_pos pi_pos hp))
  obtain ⟨i,h₀,h₁,h₂⟩ := (hh.and (hu.and hz)).exists
  let o := w i
  let κ := LongWave.offset o E
  let ν := exp κ
  let F := scale g E (data o ν 0)
  let c := shift g o ν 0 F
  let L := 2*π/ν
  have hv : 0 < ν := exp_pos _
  have hl : exp κ * L = 2*π := mul_div_cancel₀ _ hv.ne'
  have hν := (lt_div_iff₀ hp).mp (show ν < π/P from h₂)
  have heq := LongWave.placed (hD i).zero E
  obtain ⟨W,hW⟩ := radial hl o c 0
  obtain ⟨R,hR,hx'⟩ := LongWave.budget h₀ (hD i) hW
  rw [heq] at hx'
  refine ⟨o,κ,c,L,F,D i,W,R,hD i,hW,heq,?_,?_,hR,hx'.trans hr,h₁,fun x hx => ?_⟩
  · rw [show L = 2*π/ν from rfl,lt_div_iff₀ hv]; linarith [pi_pos]
  · intro x hx
    rw [zero_add]
    exact (sin_pos_of_pos_of_lt_pi (mul_pos hv hx.1)
      ((mul_lt_mul_of_pos_left hx.2 hv).trans hν)).ne'
  have hi : W.record E = Collar.base o ν c 0 0 := by
    have hg := hW.slices o.a le_rfl
    rw [heq,(hD i).zero] at hg
    exact hg
  rw [coated,hi]
  exact (isOpen_Ioo.eventually_mem hx).mono fun _ hy =>
    interior hd hy hv.ne' (hD i).zero (hs i) g 0 E

end
end Tidal.Insertion
