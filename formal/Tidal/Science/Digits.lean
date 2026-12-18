import Tidal.Science.Comparison

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! Finite joint laws of actual era lengths. In particular the
probabilities entering mutual information are identified before
the block length is sent to infinity. -/

variable {A C x y z τ ε L : ℝ} {D : Set ℝ} {Y : ℝ → ℝ}
variable (b : Logbook A C x) (c : Logbook A C y)

def Logbook.block (k i : ℕ) := (List.range k).map fun j => b.length (j+i)

theorem Logbook.cylinder (hx : Point x) {k : ℕ} (w : GaussWords k) (i : ℕ) :
    b.block k i = w.val ↔ gaussMap^[i] x ∈ gaussCylinder w.val := by
  have hh := gaussCylinderObservable_code (Entropy.digits (gaussMap^[i] x)) w.val w.property.2
  have he : b.block k i = digitPrefix (Entropy.digits (gaussMap^[i] x)) k := by
    simp only [Logbook.block,b.digits,digitPrefix,(hx.iter i).nat_digit,digit,
      Function.iterate_add_apply]
  rw [(hx.iter i).code,w.property.1,← he,gaussCylinderObservable,indicator] at hh
  split_ifs at hh <;> simp_all

def distribution (k N : ℕ) (u v : GaussWords k) :=
  (N:ℝ)⁻¹ * ∑ i ∈ Finset.range N,
    if b.block k i = u.val ∧ c.block k i = v.val then (1:ℝ) else 0

variable {k : ℕ}

theorem PairData.law (p : PairData x y) (u v : GaussWords k) :
    Tendsto (fun N => distribution b c k N u v) atTop (𝓝 (independent k u v)) := by
  have hh := p.joint.joint.2.2 0 0 u.val v.val
  simp only [distribution,b.cylinder p.continuous.valid.1,c.cylinder p.continuous.valid.2]
  exact hh

theorem PairData.single (p : PairData x y) (u : GaussWords k) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ i ∈ Finset.range N,
      if b.block k i = u.val then (1:ℝ) else 0) atTop (𝓝 (gaussMass k u)) := by
  have hh := p.joint.joint.2.2 0 0 u.val []
  have he : gaussCylinder [] = Ioo 0 1 := by simp [gaussCylinder,gaussWord]
  have h1 : gaussMeasure (Ioo 0 1) = 1 := by
    rw [gaussMeasure_Ioo le_rfl zero_le_one le_rfl,add_zero,log_one,sub_zero,one_add_one_eq_two,
      div_self log_two_pos.ne',ENNReal.ofReal_one]
  rw [he,h1,ENNReal.toReal_one,mul_one] at hh
  have hy : ∀ i, gaussMap^[i] y ∈ Ioo (0:ℝ) 1 := fun i => (p.continuous.valid.2.iter i).1
  unfold freq at hh
  simpa only [Function.iterate_zero_apply,hy,and_true,b.cylinder p.continuous.valid.1] using! hh

theorem PairData.original (p : PairData x y) (d : Logbook A C x) (u v : GaussWords k) :
    Tendsto (fun N => distribution b d k N u v) atTop (𝓝 (Entropy.diagonal k u v)) := by
  have he : d.block = b.block := by
    funext n i
    rw [Logbook.block,Logbook.block,d.digits,b.digits]
  by_cases h : v = u
  · simpa only [distribution,he,h,and_self,Entropy.diagonal,if_true] using! p.single b u
  have hv (i) : ¬(b.block k i = u.val ∧ b.block k i = v.val) :=
    fun hh => h (Subtype.ext (hh.2.symm.trans hh.1))
  simp only [distribution,he,hv,if_false,Finset.sum_const_zero,mul_zero,Entropy.diagonal,h]
  exact tendsto_const_nhds

def Logbook.clock (τ : ℝ) (i : ℕ) :=
  log (log (τ/Duration.left b.a.o b.θ b.v (b.w.bit i)))

theorem Logbook.speed (hτ : 0 < τ) {S : Set ℝ} (hr : Watch.Regular S) (hx : x ∈ S) :
    Tendsto (fun i : ℕ => b.clock τ i/i) atTop (𝓝 h) :=
  b.w.limit b.track.tail b.geodesic hτ b.zero b.chain hr hx

theorem Logbook.nat (hτ : 0 < τ) {S : Set ℝ} (hr : Watch.Regular S) (hx : x ∈ S) :
    Tendsto (fun k => shared (Entropy.diagonal k)/b.clock τ k) atTop (𝓝 1) ∧
    Tendsto (fun k => shared (independent k)/b.clock τ k) atTop (𝓝 0) :=
  information_rate (b.speed hτ hr hx)

end
end Tidal.Letter
