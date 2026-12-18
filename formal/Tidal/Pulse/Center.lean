import Tidal.Pulse.Epoch

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

/-! All separations needed to order the two events and to decide
the bit survive in the ordered field of measurements. -/

structure Core (R : Type) where
  H : R
  P : R
  r : R

def origin (a : Train) (i : ℕ) : Core ℝ := ⟨a.H i,a.o.p (a.z i),a.r i⟩

namespace Core
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def q (x : Core R) := 1/x.r
def k (x : Core R) := |x.P|/(2*x.H)
def α (x : Core R) := x.q*x.k
def β (x : Core R) := x.r*x.k
def first (x : Core R) := Pencil.center x.α x.β x.α
def last (x : Core R) := Pencil.center x.α x.β x.β
def y (x : Core R) (h : R) := x.P*h/(2*x.H)

structure Valid (x : Core R) : Prop where
  pos : 0 < x.H
  speed : 0 < |x.P|
  lower : 0 < x.r
  upper : x.r < 1
  branch : x.r ≠ 1/2
  margin : 2*x.r^2 ≠ 1
  law : 2*x.H*x.r = |x.P| * (1+x.r^2)

namespace Valid
variable {x : Core R} (e : Valid x)
include e

theorem sweep : Sweep x.H x.P x.q x.k x.α x.β := by
  have hr := e.lower
  have hh := e.pos
  have hp := e.speed
  refine ⟨⟨(one_lt_div hr).mpr (by simpa using e.upper),by unfold k; positivity,rfl,?_,?_⟩,hh,rfl⟩
  · unfold β q
    field_simp
  unfold α β k q
  field_simp
  linarith only [e.law]

theorem threshold : x.q ≠ 2 := by
  rw [q,ne_eq,div_eq_iff e.lower.ne']
  exact fun h => e.branch (by linarith)

theorem level : x.q^2 ≠ 2 := by
  rw [q,div_pow,one_pow,ne_eq,div_eq_iff (sq_pos_of_pos e.lower).ne']
  exact Ne.symm e.margin

theorem decision : x.q < 2 ↔ 1/2 < x.r := by
  rw [q,div_lt_iff₀ e.lower,div_lt_iff₀' two_pos]

end Valid
end Core

variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ} {C : ℝ}

structure Anchor {ι : Type} (s : Scale ι) (a : ι → Train) (j : ι → ℕ) (x : Core s.K) : Prop
    extends x.Valid where
  H : Read s (fun i => (a i).H (j i)) x.H
  P : Read s (fun i => (a i).o.p ((a i).z (j i))) x.P
  r : Read s (fun i => (a i).r (j i)) x.r

theorem cut_sq (s : Scale ι) : 2*(s.embed Flux.cutLevel)^2 = 1 := by
  have hu : 2*Flux.cutLevel^2 = 1 := by
    rw [Flux.cutLevel,div_pow,one_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  simpa only [map_mul,map_ofNat,map_pow,map_one] using congrArg s.embed hu

theorem Epoch.base (e : Epoch s a j C) : ∃ x, Anchor s a j x := by
  obtain ⟨H,hH⟩ := of_bound s (a := 1) (f := fun i => (a i).H (j i))
    (e.control.mono fun i hi => by rw [abs_of_pos (Timing.Chain.energy_pos _)]; exact hi.late.h_le _)
  obtain ⟨P,hP⟩ := bounded hH (f := fun i => (a i).o.p ((a i).z (j i)))
    (.of_forall fun i => ((a i).vlt _).le)
  obtain ⟨r,hr⟩ := of_bound s (f := fun i => (a i).r (j i)) (a := 1) (.of_forall fun i => by
    obtain ⟨hp,hi⟩ := (a i).observed (j i)
    rw [abs_of_pos hp]; exact hi.le)
  have hp := e.positive hP.abs (e.control.mono fun _ h => h.late.speed _)
  have hh : 0 < H := hp.trans_le (hP.abs.le hH (.of_forall fun i => ((a i).vlt _).le))
  have he := (((Read.two s).mul hH).mul hr).eq (hP.abs.mul ((Read.one s).add (hr.pow 2)))
    (.of_forall fun i => (phase_eq ((a i).vpos (j i)) ((a i).vlt _)).2.2)
  have hv : 0 < r := pos_of_mul_pos_right (he.symm ▸ mul_pos hp (by positivity)) (by positivity)
  have hb := e.gap (hr.sub (Read.one s).half) (e.control.mono fun _ h => h.branch _)
  have hm := e.gap (hr.sub (Read.const s Flux.cutLevel)) (e.control.mono fun _ h => h.margin _)
  refine ⟨⟨H,P,r⟩,⟨hh,hp,hv,?_,sub_ne_zero.mp hb,?_,he⟩,hH,hP,hr⟩
  · have hl := e.gap ((Read.one s).sub hr) (e.control.mono fun i hi => by
      rw [abs_of_pos (sub_pos.mpr ((a i).observed (j i)).2),mul_comm]
      exact hi.late.gap _)
    exact (hr.le (Read.one _) (.of_forall fun i => ((a i).observed _).2.le)).lt_of_ne
      (sub_ne_zero.mp hl).symm
  · have hs := cut_sq s
    intro h
    apply hm
    change 2*r^2 = 1 at h
    have hz : 0 < s.embed Flux.cutLevel := Read.nn (by unfold Flux.cutLevel; positivity)
    exact sub_eq_zero.mpr ((sq_eq_sq₀ hv.le hz.le).mp (mul_left_cancel₀ two_ne_zero (h.trans hs.symm)))

end
end Tidal.Pulse
