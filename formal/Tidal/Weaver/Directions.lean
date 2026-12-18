import Tidal.Weaver.Variables

open Set Filter Topology Real
namespace Tidal.Weaver
noncomputable section
open Tidal.Domain
open scoped ContDiff Classical

/-! The derivatives used below are along the vectors
T = -R ∂R and X = R sqrt(alpha) ∂x. -/

def time (p : Point) : Point := (-p.1,0)
def side (g : Metric) (p : Point) : Point := (0,p.1*g.m p)
def line (p v : Point) (s : ℝ) := (p.1+s*v.1,p.2+s*v.2)
def Along (p v : Point) (f : Scalar) (a : ℝ) :=
  HasDerivAt (fun s => f (line p v s)) a 0

variable {p v : Point} {f k : Scalar} {a b : ℝ}

theorem line_zero (p v : Point) : line p v 0 = p := by simp [line]

theorem line_diff (p v : Point) : HasDerivAt (line p v) v 0 := by
  simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const v.1).const_add p.1).prodMk
        (((hasDerivAt_id' (0:ℝ)).mul_const v.2).const_add p.2)

theorem raw (hf : DifferentiableAt ℝ f p) (v : Point) :
    Along p v f (v.1*rad f p+v.2*ang f p) :=
  motion hf (line_diff p v).fst (line_diff p v).snd (line_zero p v)

theorem temporal (hf : DifferentiableAt ℝ f p) :
    Along p (time p) f (-p.1*rad f p) := by simpa [time] using raw hf (time p)

theorem spatial (hf : DifferentiableAt ℝ f p) (g : Metric) :
    Along p (side g p) f (p.1*g.m p*ang f p) := by simpa [side] using raw hf (side g p)

namespace Along

theorem unique (ha : Along p v f a) (hb : Along p v f b) : a = b := HasDerivAt.unique ha hb

theorem eq (h : Along p v f a) (he : a = b) : Along p v f b := he ▸ h

theorem const (p v : Point) (c : ℝ) : Along p v (fun _ => c) 0 := hasDerivAt_const _ _

theorem radius (p v : Point) : Along p v Prod.fst v.1 := (line_diff p v).fst

theorem add (hf : Along p v f a) (hk : Along p v k b) :
    Along p v (fun t => f t+k t) (a+b) := HasDerivAt.add hf hk

theorem sub (hf : Along p v f a) (hk : Along p v k b) :
    Along p v (fun t => f t-k t) (a-b) := HasDerivAt.sub hf hk

theorem neg (hf : Along p v f a) : Along p v (fun t => -f t) (-a) := HasDerivAt.neg hf

theorem mul (hf : Along p v f a) (hk : Along p v k b) :
    Along p v (fun t => f t*k t) (a*k p+f p*b) := by
  simpa only [line_zero] using! HasDerivAt.mul hf hk

theorem div (hf : Along p v f a) (hk : Along p v k b) (hp : k p ≠ 0) :
    Along p v (fun t => f t/k t) ((a*k p-f p*b)/k p^2) := by
  simpa only [line_zero] using! HasDerivAt.div hf hk (by simpa only [line_zero])

theorem scale (hf : Along p v f a) (c : ℝ) :
    Along p v (fun t => c*f t) (c*a) := HasDerivAt.const_mul c hf

theorem divConst (hf : Along p v f a) (c : ℝ) :
    Along p v (fun t => f t/c) (a/c) := HasDerivAt.div_const hf c

theorem sq (hf : Along p v f a) : Along p v (fun t => f t^2) (2*f p*a) := by
  simpa only [pow_two,two_mul,add_mul,mul_comm a] using! hf.mul hf

theorem exp (hf : Along p v f a) :
    Along p v (fun t => Real.exp (f t)) (Real.exp (f p)*a) := by
  simpa only [line_zero] using! HasDerivAt.exp hf

theorem sqrt (hf : Along p v f a) (hp : 0 < f p) :
    Along p v (fun t => √(f t)) (a/(2*√(f p))) := by
  simpa only [line_zero] using! HasDerivAt.sqrt hf (by simpa only [line_zero] using hp.ne')

end Along

end
end Tidal.Weaver
