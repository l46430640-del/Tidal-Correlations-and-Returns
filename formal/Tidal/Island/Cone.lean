import Tidal.Island.Tracks

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Island
noncomputable section
open scoped NNReal

open Real LocalWave Weaver Quadrature
open scoped ContDiff ENat
variable {A B x y z t v C ρ P : ℝ} {W : Wave} {J K : Set ℝ}
  {g : World} {a : ℝ → ℝ} {u b : Values} {p : Point}
open Horizon
structure Zone (g : World) (A x z ρ C : ℝ) (J : Set ℝ) (W : Wave) : Prop where
  model : Mosaic.Model A ρ C J W
  space : |x-z|+2*(C*exp (-A)) < ρ
  start : ∀ y, |y-x| ≤ 2*(C*exp (-A)) →
    (g.record A).Germ ((Collar.trace W A).move (-z)) y

namespace Zone
variable (h : Zone g A x z ρ C J W)
include h

theorem inside (hy : |y-x| ≤ 2*(C*exp (-A))) : |y-z| ≤ ρ := by
  linarith only [abs_sub_le y x z,hy,h.space]

theorem comparison (hg : Solution P g) (ht : A ≤ t) (hy : |y-x| ≤ C*exp (-A)) :
    sheet W z (t,y) = Reduced.full g (t,y) := by
  let d (s : ℝ) := C*exp (-s)
  let S := cone A t x (fun s => d A+d s)
  have hr := exponential h.model.positive
  have hh {p : Point} (hp : p ∈ S) : |p.2-z| ≤ ρ :=
    h.inside (hp.2.trans (by change d A+d p.1 ≤ 2*d A; linarith only [show d p.1 ≤ d A from hr.dec.antitone hp.1.1]))
  have hu : ContinuousOn (sheet W z) S := by
    obtain ⟨R,hR,hs,_⟩ := h.model.regular
    let l (p : Point) := (p.1,p.2-z)
    have hl : ContinuousOn l S := by unfold l; fun_prop
    have hm : MapsTo l S (Ici A ×ˢ Ioo (-R) R) := fun _ hp =>
      ⟨hp.1.1,abs_lt.mp ((hh hp).trans_lt hR)⟩
    have hw (j) : ContinuousOn (fun p : Point => W.y p.1 (p.2-z) j) S :=
      (hs.1 j).continuousOn.comp hl hm
    have hq : ContinuousOn (fun p : Point => W.q p.1 (p.2-z)) S := hs.2.continuousOn.comp hl hm
    apply continuousOn_pi.mpr
    rintro (i|i)
    · fin_cases i <;> simp [sheet,state,Reduced.join,AreaWave.pack,LocalWave.gradient,
        speed,amplitude,shear,Y,Z,inverse] <;> fun_prop
    cases i
    · exact hw _
    exact hq
  have hv (p : Point) (hp : p ∈ S) (i) :
      |(1:ℝ)*Reduced.system.V (point id (sheet W z) p) i| ≤ d p.1 := by
    rw [one_mul]
    apply (Reduced.velocity _ _).trans
    rw [Horizon.point,sheet,light,speed]
    unfold d
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (h.model.inverse _ (hh hp) _ hp.1.1) (exp_pos _).le
  refine agreement (forwards A t) (hr.forward A t (d A)) (Reduced.sol hg) hu
    (fun _ hp ha => tracks h.model ha (hh hp)) hv ?_
    (show (t,y) ∈ S from ⟨right_mem_Icc.mpr ht,
      hy.trans (le_add_of_nonneg_right (hr.pos t).le)⟩)
  intro u h₀
  have hb : |u-x| ≤ 2*(C*exp (-A)) := by simpa only [two_mul] using h₀
  exact initial hg h.model (h.inside hb) (h.start _ hb)

theorem speed_bound (hg : Solution P g) (ht : A ≤ t) (hy : |y-x| ≤ C*exp (-A)) :
    AreaWave.a g.v (t,y) ≤ C*exp (-t) := by
  change Reduced.speed (Reduced.full g (t,y)) ≤ _
  rw [← h.comparison hg ht hy,sheet,light,speed,mul_comm C]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact h.model.inverse _ (h.inside (by linarith only [hy,abs_nonneg (y-x)])) t ht

end Zone

end
end Tidal.Island
