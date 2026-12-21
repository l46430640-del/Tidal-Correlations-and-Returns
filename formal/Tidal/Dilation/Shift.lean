import Tidal.Dilation.Model
import Tidal.Pulse.Change

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Dilation
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame Quadrature
open scoped ContDiff Classical

variable {s m : Model} {a b c d k t x y : ℝ} {p : Point} {u v : Frame.Vector}

def form (s : Model) (p : Point) := Marked.gauge s.A s.K s.b s.g p

def offset (s m : Model) (k : ℝ) (i : Fin 2) (x : ℝ) :=
  k*form m (s.A,x) i-s.b i x

def shift (s m : Model) (k : ℝ) (i : Fin 2) (x : ℝ) :=
  ∫ y in (0:ℝ)..x, offset s m k i y

theorem offset_cont (s m : Model) (k : ℝ) (i : Fin 2) : Continuous (offset s m k i) :=
  (continuous_const.mul ((contDiff_pi.mp m.field (.inr i)).continuous.comp
    (continuous_const.prodMk continuous_id))).sub (s.initial.smooth i).continuous

theorem shift_diff (s m : Model) (k : ℝ) (i : Fin 2) (x : ℝ) :
    HasDerivAt (shift s m k i) (offset s m k i x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((offset_cont s m k i).intervalIntegrable _ _)
    ((offset_cont s m k i).stronglyMeasurableAtFilter ..)
    (offset_cont s m k i).continuousAt

theorem shift_smooth (s m : Model) (k : ℝ) (i : Fin 2) : ContDiff ℝ 1 (shift s m k i) := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun x => (shift_diff ..).differentiableAt,
    (offset_cont s m k i).congr fun x => (shift_diff s m k i x).deriv.symm⟩

theorem Related.fixed (h : Related s m k) (i : Fin 2) (p : Point) :
    k*form m p i-form s p i = offset s m k i p.2 := by
  have hd (t : ℝ) :
      HasDerivAt (fun u => k*form m (u,p.2) i-form s (u,p.2) i) 0 t := by
    have he (s : Model) := hasDerivAt_pi.mp (Marked.derivative s.solution s.A s.K s.b t p.2) i
    apply (((he m).const_mul k).sub (he s)).congr_deriv
    have := h.pos
    have := s.positive
    fin_cases i <;> simp [h.same,h.twist] <;> field_simp <;> ring
  obtain ⟨_,_,he⟩ := Pulse.mean (t := s.A) (u := p.1) (g := fun _ => 0)
    (fun t _ => hd t)
  simp only [mul_zero,form,Marked.data] at he
  exact sub_eq_zero.mp he

theorem plain (s : Model) (hk : 0 < k) (i : Fin 2) (x : ℝ) :
    offset s (change s hk) k i x = 0 := by
  change k*Marked.gauge s.A _ _ _ (s.A,x) i - _ = _
  rw [Marked.data]
  exact sub_eq_zero.mpr (mul_div_cancel₀ _ hk.ne')

end
end Tidal.Dilation
