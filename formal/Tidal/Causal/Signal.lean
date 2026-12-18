import Tidal.Causal.Barrier

open Set Filter Topology Real
namespace Tidal.Causal
noncomputable section
open Tidal.Frame Turn Shadow Tidal.Data Tidal.Domain MeasureTheory
open scoped Classical ContDiff

open Weaver Axis
variable {g : Weaver.Metric} {p : Point} {d : Frame.Vector}
  {T θ : ℝ → ℝ} {a b A β C r : ℝ} {o : Orbit}

def Directed (g : Weaver.Metric) (p : Point) (d : Frame.Vector) : Prop :=
  0 ≤ d.o ∧ Frame.inner (Vacuum.eval g p d) (Vacuum.eval g p d) ≤ 0

/-- Causal arcs in arbitrary parameter, on the universal cover.
The orbit velocities need not be given in advance. -/
structure Ray (g : Weaver.Metric) (T θ : ℝ → ℝ) (a b : ℝ) : Prop where
  order : a ≤ b
  time : AbsolutelyContinuousOnInterval T a b
  angle : AbsolutelyContinuousOnInterval θ a b
  causal : ∀ᵐ t : ℝ, t ∈ Icc a b →
    ∃ d : Frame.Vector, d.o = deriv T t ∧ d.b = deriv θ t ∧ Directed g (radius (T t,θ t)) d

theorem speed (s : Cylinder g) (hp : 0 < p.1) (h : Directed g p d) :
    |d.b| ≤ p.1*g.m p*d.o := by
  have hb := Vacuum.Bpos s hp
  have hn := Vacuum.Npos g hp
  have he := h.2
  unfold Frame.inner at he
  have ha : |Vacuum.eval g p d B| ≤ Vacuum.N g p*d.o := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg hn.le h.1)
    rw [sq_abs]
    change _ ≤ (Vacuum.eval g p d O)^2
    nlinarith only [he,sq_nonneg (Vacuum.eval g p d Axis.X),sq_nonneg (Vacuum.eval g p d Y)]
  change |Vacuum.Bx g p*d.b| ≤ _ at ha
  rw [abs_mul,abs_of_pos hb,← Vacuum.light s hp,mul_assoc,mul_assoc] at ha
  rw [mul_assoc]
  exact le_of_mul_le_mul_left ha hb

theorem Ray.mono (h : Ray g T θ a b) : MonotoneOn T (Icc a b) := by
  refine forward h.time h.order ?_
  filter_upwards [h.causal] with t ht hm
  obtain ⟨_,hd,_,hd'⟩ := ht hm
  exact hd'.1.trans_eq hd

def Match (g : Weaver.Metric) (o : Orbit) (β r c : ℝ) :=
  ∀ t ≥ o.a, ∀ x, strip o β r t x →
    g.state (radius (o.T t,x)) = radial o c (t,x)

theorem Ray.stays (s : Cylinder g) (h : Ray g T θ a b)
    (ht : Tail o C) (hβ : |β| = 1) (hb : budget o o.a < r)
    (ha : o.T o.a ≤ T a) (hs : Clear β r (T a,θ a)) (c : ℝ) (hm : Match g o β r c) :
    Clear β r (T b,θ b) := by
  apply barrier h.order h.time h.angle hβ hs
  filter_upwards [h.causal] with t hv hu hc
  obtain ⟨d,hd,hd',he⟩ := hv hu
  obtain ⟨u,hu',heq⟩ := covers o (ha.trans (h.mono (left_mem_Icc.mpr h.order) hu hu.1))
  have hz : strip o β r u (θ t) := by
    have hp := reach_pos (T t)
    unfold strip
    rw [show budget o u = reach (T t) by rw [Data.budget,heq]]
    linarith only [hc,hp,hb]
  have hq : g.m (radius (T t,θ t)) = 1 / o.n u := by
    rw [← heq]
    exact congrFun (hm u hu' _ hz) 0
  have hl := speed s (radius_pos _) he
  rw [hd',hd,hq] at hl
  apply hl.trans
  apply mul_le_mul_of_nonneg_right _ (he.1.trans_eq hd)
  change exp (-(T t)) * (1 / o.n u) ≤ _
  rw [← heq,o.area_eq hu',← div_eq_mul_one_div,div_le_iff₀ (o.npos hu'),mul_comm]
  exact ht.speed hu'

end
end Tidal.Causal
