import Tidal.Weaver.Input

open Set Filter Topology Real
namespace Tidal.Weaver
noncomputable section
open Tidal.Domain
open scoped ContDiff Classical

/-! Restore a circle of length L and reverse its orientation.
This gives the sign of the connection used in the Letter without
assuming a second version of the global existence theorem. -/

def point (L : ℝ) (p : Point) : Point := (p.1,-p.2/L)
def orient (L a : ℝ) (f : Scalar) (p : Point) := a*f (point L p)

def Metric.turn (g : Metric) (L : ℝ) : Metric :=
  ⟨orient L 1 g.U,orient L 1 g.A,orient L (L^2) g.α,orient L 1 g.β,
    orient L (-1/L) g.G,orient L (-1/L) g.H⟩

variable {L : ℝ} {p : Point} {g : Metric} {f : Scalar}

theorem Regular.orient (h : Regular 1 f) (hL : 0 < L) (a : ℝ) :
    Regular L (Weaver.orient L a f) := by
  refine ⟨fun {p} hp => contDiffAt_const.mul
    ((h.smooth (p := point L p) hp).comp p (by unfold point; fun_prop)),?_⟩
  intro r hr x
  simp only [Weaver.orient,point]
  rw [show -(x+L)/L = -x/L-1 by field_simp; ring]
  exact congrArg (a*·) ((h.period hr).sub_eq _)

theorem rad_turn (hf : Regular 1 f) (hL : 0 < L) (hp : 0 < p.1) (a : ℝ) :
    rad (orient L a f) p = a*rad f (point L p) := by
  exact (radial ((hf.orient hL a).d hp)).unique
    ((radial (hf.d (p := point L p) hp)).const_mul a)

theorem ang_turn (hf : Regular 1 f) (hL : 0 < L) (hp : 0 < p.1) (a : ℝ) :
    ang (orient L a f) p = (-a/L)*ang f (point L p) := by
  apply (angular ((hf.orient hL a).d hp)).unique
  have hd := ((hasDerivAt_id' p.2).neg.div_const L)
  convert! ((angular (hf.d (p := point L p) hp)).comp p.2 hd).const_mul a using 1
  unfold point
  ring

theorem rr_turn (hf : Regular 1 f) (hL : 0 < L) (hp : 0 < p.1) :
    rad (rad (orient L 1 f)) p = rad (rad f) (point L p) := by
  apply (radial (((hf.orient hL 1).partial _).d hp)).unique
  apply (radial ((hf.partial (1,0)).d (p := point L p) hp)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hp] with s hs
  exact (rad_turn hf hL (p := (s,p.2)) hs 1).trans (one_mul _)

theorem xx_turn (hf : Regular 1 f) (hL : 0 < L) (hp : 0 < p.1) :
    ang (ang (orient L 1 f)) p = ang (ang f) (point L p)/L^2 := by
  have he : (fun x => ang (orient L 1 f) (p.1,x)) =
      (fun x => orient L (-1/L) (ang f) (p.1,x)) :=
    funext fun x => ang_turn hf hL (p := (p.1,x)) hp 1
  have ha := angular ((((hf.orient hL 1).partial (0,1)).d hp))
  change HasDerivAt (fun x => ang (orient L 1 f) (p.1,x)) _ _ at ha
  rw [he] at ha
  rw [ha.unique (angular (((hf.partial _).orient hL (-1/L)).d hp)),
    ang_turn (hf.partial _) hL hp]
  unfold ang
  ring

theorem sqrt_turn (hL : 0 < L) (α : ℝ) : √(L^2*α) = L*√α := by
  rw [sqrt_mul (sq_nonneg _),sqrt_sq hL.le]

theorem turn_development (hg : Development 1 1 g) (hL : 0 < L) :
    Development L (-1) (g.turn L) := by
  refine ⟨hg.U.orient hL _,hg.A.orient hL _,hg.α.orient hL _,hg.β.orient hL _,
    hg.G.orient hL _,hg.H.orient hL _,?_⟩
  intro p hp
  have he := hg.equations (p := point L p) hp
  have ha := he.positive
  have hm := sqrt_pos.mpr ha
  have hr : (point L p).1 = p.1 := rfl
  constructor <;> simp only [Metric.turn,rr_turn hg.U hL hp,rr_turn hg.A hL hp,
    xx_turn hg.U hL hp,xx_turn hg.A hL hp,rad_turn hg.U hL hp,ang_turn hg.U hL hp,
    rad_turn hg.A hL hp,ang_turn hg.A hL hp,rad_turn hg.β hL hp,ang_turn hg.β hL hp,
    rad_turn hg.α hL hp,ang_turn hg.α hL hp,rad_turn hg.G hL hp,rad_turn hg.H hL hp,
    orient,one_mul,sqrt_turn hL]
  · exact mul_pos (sq_pos_of_pos hL) ha
  · rw [he.β,hr]
    simp only [h,sqrt_turn hL]
    field_simp
  · rw [he.constraint,hr]
    field_simp
    ring
  · rw [he.α,hr]
    ring
  · rw [sub_eq_iff_eq_add.mp he.U,hr]
    field_simp
    ring
  · rw [sub_eq_iff_eq_add.mp he.A,hr]
    field_simp
    ring
  · rw [he.G]
    ring
  · rw [he.H,hr]
    field_simp

end
end Tidal.Weaver
