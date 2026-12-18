import Tidal.Sharp.Tail

open Set Filter Topology Real
namespace Tidal.Sharp
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse Spectral
open scoped Classical

/-! The logarithmic precision may depend on the individual observation.
Track the scaled error through every operation on the sweep. -/

variable {ι : Type} {s : Scale ι} {b : ι → ℝ} {f g : ι → ℝ} {x : s.K}
variable {F G : ι → ℂ} {z : Z s.K}

def Fast (s : Scale ι) (b : ι → ℝ) (f : ι → ℝ) : Prop :=
  Read s (fun i => exp (b i)*f i) 0

def CFast (s : Scale ι) (b : ι → ℝ) (F : ι → ℂ) : Prop :=
  CRead s (fun i => (exp (b i):ℂ)*F i) 0

namespace Fast
theorem congr (h : Fast s b f) (e : f =ᶠ[s.u] g) : Fast s b g :=
  Read.congr h (e.mono fun _ hi => by simp only [hi])

theorem estimate (h : Fast s b f) : ∀ᶠ i in s.u, |f i| ≤ exp (-(b i)) := by
  filter_upwards [(Read.abs h).lt (Read.one s) (by simp)] with i hi
  rw [abs_mul,abs_of_pos (exp_pos _)] at hi
  rw [exp_neg,inv_eq_one_div,le_div_iff₀ (exp_pos _),mul_comm]
  exact hi.le

theorem of_bound
    (hf : ∀ᶠ i in s.u, |f i| ≤ exp (-(b i+s.height i))) : Fast s b f := by
  refine small_iff.mpr ⟨1,one_pos,?_⟩
  filter_upwards [hf] with i hi
  rw [abs_mul,abs_of_pos (exp_pos _)]
  apply (mul_le_mul_of_nonneg_left hi (exp_pos _).le).trans
  rw [← exp_add]
  exact le_of_eq (by congr 1; ring)

theorem add (h : Fast s b f) (k : Fast s b g) : Fast s b (fun i => f i+g i) := by
  simpa only [Fast,mul_add,zero_add] using Read.add h k

theorem neg (h : Fast s b f) : Fast s b (fun i => -f i) := by
  simpa only [Fast,mul_neg,neg_zero] using Read.neg h

theorem sub (h : Fast s b f) (k : Fast s b g) : Fast s b (fun i => f i-g i) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : Fast s b f) (k : Read s g x) : Fast s b (fun i => f i*g i) := by
  simpa only [Fast,mul_assoc,zero_mul] using Read.mul h k

theorem cancel (h : Fast s b (fun i => f i*g i)) (k : Read s g x) (hx : x ≠ 0) :
    Fast s b f := by
  have hh := h.mul (k.inv hx)
  exact hh.congr ((k.nonzero hx).mono fun i hi => mul_inv_cancel_right₀ hi _)

theorem pair (h : Fast s (b/2) f) (k : Fast s (b/2) g) :
    Fast s b (fun i => f i*g i) := by
  have hd := Read.mul h k
  rw [zero_mul] at hd
  apply hd.congr
  filter_upwards with i
  rw [show b i = (b/2) i+(b/2) i by change b i = b i/2+b i/2; ring,exp_add]
  ring

theorem cast (h : Fast s b f) : CFast s b (fun i => (f i : ℂ)) := by
  simpa only [CFast,Complex.ofReal_mul,map_zero] using Read.cast h

theorem abs (h : Fast s b f) : Fast s b (fun i => |f i|) := by
  have ht := Read.abs h
  rw [abs_zero] at ht
  exact ht.congr (.of_forall fun i => by simp only [abs_mul,abs_of_pos (exp_pos _)])

end Fast

namespace CFast
theorem congr (h : CFast s b F) (e : F =ᶠ[s.u] G) : CFast s b G :=
  CRead.congr h (e.mono fun _ hi => by simp only [hi])

theorem zero (s : Scale ι) (b : ι → ℝ) : CFast s b (fun _ => 0) := by
  simpa only [CFast,mul_zero] using CRead.zero s

theorem add (h : CFast s b F) (k : CFast s b G) : CFast s b (fun i => F i+G i) := by
  simpa only [CFast,mul_add,zero_add] using CRead.add h k

theorem neg (h : CFast s b F) : CFast s b (fun i => -F i) := by
  simpa only [CFast,mul_neg,neg_zero] using CRead.neg h

theorem sub (h : CFast s b F) (k : CFast s b G) : CFast s b (fun i => F i-G i) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : CFast s b F) (k : CRead s G z) : CFast s b (fun i => F i*G i) := by
  simpa only [CFast,mul_assoc,zero_mul] using CRead.mul h k

theorem cancel (h : CFast s b (fun i => F i*G i)) (k : CRead s G z) (hz : z ≠ 0) :
    CFast s b F := by
  have hh := CRead.div h k hz
  rw [zero_div] at hh
  exact hh.congr ((k.nonzero hz).mono fun i hi => by simp only [← mul_assoc,mul_div_cancel_right₀ _ hi])

theorem re (h : CFast s b F) : Fast s b (fun i => (F i).re) := by
  simpa only [Fast,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    using! CRead.re h

theorem star (h : CFast s b F) : CFast s b (fun i => star (F i)) := by
  simpa only [CFast,star_mul,Complex.star_def,Complex.conj_ofReal,mul_comm,star_zero] using CRead.star h

theorem pair (h : CFast s (b/2) F) (k : CFast s (b/2) G) :
    CFast s b (fun i => F i*G i) := by
  have hd := CRead.mul h k
  rw [zero_mul] at hd
  apply hd.congr
  filter_upwards with i
  rw [show b i = (b/2) i+(b/2) i by change b i = b i/2+b i/2; ring,exp_add,Complex.ofReal_mul]
  ring

end CFast

end
end Tidal.Sharp
