import Tidal.Paths.Chord

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

abbrev speed (s : Model) := AreaWave.a s.g.v

/-- A lifted causal curve, in arbitrary parameter. Only the transverse
component needs to be lifted, and the clock may run more slowly. -/
structure Past (s : Model) (a b : ℝ) (T x τ : ℝ → ℝ) : Prop where
  order : a ≤ b
  time : AbsolutelyContinuousOnInterval T a b
  position : AbsolutelyContinuousOnInterval x a b
  clock : AbsolutelyContinuousOnInterval τ a b
  directed : ∀ᵐ t : ℝ, t ∈ Icc a b → 0 ≤ deriv T t ∧
    ∃ v : Frame.Vector, v.o = deriv T t ∧ v.b = deriv x t ∧
      (deriv τ t)^2 ≤ -s.metric (T t,x t) v v

theorem causal (s : Model) (z : Point) {v : Frame.Vector}
    (h : d^2 ≤ -s.metric z v v) :
    (v.b/speed s z)^2+(d/s.N z)^2 ≤ v.o^2 := by
  have hn := s.Npos z
  have hb := s.Bpos z
  unfold Model.metric Frame.inner at h
  rw [show s.eval z v Axis.O = s.N z*v.o from rfl,
    show s.eval z v Axis.B = s.Bx z*v.b from rfl] at h
  unfold speed
  rw [← s.light,div_div_eq_mul_div,div_pow,div_pow,← add_div,div_le_iff₀ (by positivity)]
  nlinarith only [h,sq_nonneg (s.eval z v Axis.X),sq_nonneg (s.eval z v Axis.Y)]

theorem enlarge {u v : ℝ} (h : (u/a)^2+(v/b)^2 ≤ t^2)
    (ha : 0 < a) (hb : 0 < b) (hc : a ≤ C) (hn : b ≤ N) :
    (u/C)^2 + (v/N)^2 ≤ t^2 := by
  simp only [div_pow] at h ⊢
  exact (add_le_add (div_le_div_of_nonneg_left (sq_nonneg u) (by positivity)
    (pow_le_pow_left₀ ha.le hc 2)) (div_le_div_of_nonneg_left (sq_nonneg v)
    (by positivity) (pow_le_pow_left₀ hb.le hn 2))).trans h

variable {s : Model}

theorem Past.mono (h : Past s a b T x τ) : MonotoneOn T (Icc a b) :=
  Causal.forward h.time h.order (h.directed.mono fun _ ht hi => (ht hi).1)

theorem Past.secant (h : Past s a b T x τ) (hi : a ≤ i) (hj : j ≤ b) (hij : i ≤ j)
    (hc : ∀ t ∈ Icc i j, speed s (T t,x t) ≤ C ∧ s.N (T t,x t) ≤ N) :
    ((x j-x i)/C)^2 + ((τ j-τ i)/N)^2 ≤ (T j-T i)^2 := by
  have hu : uIcc i j ⊆ uIcc a b := by
    rw [uIcc_of_le h.order,uIcc_of_le hij]
    exact Icc_subset_Icc hi hj
  apply chord (h.time.mono hu) (h.position.mono hu) (h.clock.mono hu) hij
  filter_upwards [h.directed] with t ht hh
  obtain ⟨hd,v,ho,hb,hv⟩ := ht (Icc_subset_Icc hi hj hh)
  have hh' := causal _ _ hv
  rw [ho,hb] at hh'
  exact ⟨hd,enlarge hh' (a_pos ..) (s.Npos _) (hc t hh).1 (hc t hh).2⟩

end
end Tidal.Paths
