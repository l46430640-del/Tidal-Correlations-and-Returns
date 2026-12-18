import Tidal.Symmetry.Normal

open Set Filter Topology Real
namespace Tidal.Symmetry
noncomputable section
open Tidal.Frame Tidal.Vacuum Tidal.Weaver
open Axis
open scoped ContDiff Classical

/-! Positive twist magnitude as a choice of scale. On the universal
cover divide the metric by K squared and pull back by multiplication
by K in the two cyclic coordinates. The orbit area and the period in
the quotient angle are unchanged. -/

def withTwist (g : Weaver.Metric) (K : ℝ) : Weaver.Metric :=
  ⟨g.U,g.A,g.α,fun p => g.β p-log K,fun p => g.G p/K,fun p => g.H p/K⟩

def stretch (K : ℝ) (v : Frame.Vector) : Frame.Vector := ⟨v.o,K*v.x,K*v.y,v.b⟩

variable {g : Weaver.Metric} {K : ℝ} {f : Scalar} {p : Point}

private theorem shifted (hf : Regular L f) (a : ℝ) : Regular L (fun p => f p-a) :=
  ⟨fun hp => (hf.smooth hp).sub contDiffAt_const,
    fun h x => congrArg (·-a) (hf.period h x)⟩

private theorem reduced (hf : Regular L f) (a : ℝ) : Regular L (fun p => f p/a) :=
  ⟨fun hp => (hf.smooth hp).div_const _,
    fun h x => congrArg (·/a) (hf.period h x)⟩

private theorem reduce_r (hf : Regular L f) (hp : 0 < p.1) (a : ℝ) :
    rad (fun p => f p/a) p = rad f p/a :=
  (radial ((reduced hf a).d hp)).unique ((radial (hf.d hp)).div_const a)

theorem development (s : Cylinder g) (hk : 0 < K) :
    Development L (-K) (withTwist g K) := by
  refine ⟨s.U,s.A,s.α,shifted s.β _,reduced s.G _,reduced s.H _,?_⟩
  intro p hp
  have h := s.equations hp
  have hr := (radial ((shifted s.β (log K)).d hp)).unique ((radial (s.β.d hp)).sub_const (log K))
  have hx := (angular ((shifted s.β (log K)).d hp)).unique ((angular (s.β.d hp)).sub_const (log K))
  have he : exp (2*(g.β p-log K)) = exp (2*g.β p)/K^2 := by
    rw [mul_sub,exp_sub,two_mul (log K),exp_add,exp_log hk,sq]
  refine ⟨h.positive,?_,?_,?_,h.U,h.A,?_,?_⟩ <;>
    simp only [withTwist,hr,hx,reduce_r s.G hp,reduce_r s.H hp,he]
  · rw [h.β]
    field_simp
  · exact h.constraint
  · rw [h.α]
    field_simp
  · rw [h.G]
    ring
  rw [h.H]
  field_simp

theorem lapse (g : Weaver.Metric) (hk : 0 < K) (p : Point) :
    N (withTwist g K) p = N g p/K := by
  simp only [withTwist,N,exp_sub,exp_log hk]
  ring

theorem coframe_scale (g : Weaver.Metric) (hk : 0 < K) (p : Point) (v : Frame.Vector) (i : Axis) :
    eval (withTwist g K) p v i = eval g p (stretch K v) i / K := by
  cases i <;> simp only [eval,Bx,stretch,withTwist,Vacuum.U,Vacuum.V,
    Weaver.Metric.m,N,exp_sub,exp_log hk] <;>
    field_simp

theorem twist_rate (g : Weaver.Metric) (hk : 0 < K) (p : Point) :
    K * (withTwist g K).D p = g.D p := by
  simp only [withTwist,Weaver.Metric.D,exp_sub,exp_log hk]
  field_simp

theorem normalized (g : Weaver.Metric) (hk : 0 < K) (p : Point) (hp : 0 < p.1) :
    p.1*Bx (withTwist g K) p/N (withTwist g K) p = 1/g.m p ∧
    K*N (withTwist g K) p*U (withTwist g K) p/p.1^2 = g.D p := by
  constructor
  · rw [Bx]
    have := Npos (withTwist g K) hp
    field_simp
    rfl
  rw [lapse g hk]
  simp only [withTwist,N,Vacuum.U,Weaver.Metric.D,exp_neg]
  field_simp

end
end Tidal.Symmetry
