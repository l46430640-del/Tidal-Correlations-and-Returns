import Tidal.Residue.Zero

open Set Filter Topology Real
namespace Tidal.Residue
noncomputable section
open scoped Classical

variable {ι : Type} {s : Scale ι} {f g : ι → ℝ} {x y : s.K}

def Scale.real (s : Scale ι) (a : ℝ) : s.K :=
  s.reduce ⟨Germ.const a,fun b hb => by rw [← Germ.const_abs]; exact (s.grows |a| hb).le⟩

theorem Read.real (s : Scale ι) (a : ℝ) : Read s (fun _ => a) (s.real a) :=
  ⟨fun b hb => by
    change |(Germ.const a:s.G)| ≤ _
    rw [← Germ.const_abs]
    exact (s.grows |a| hb).le,rfl⟩

def Scale.embed (s : Scale ι) : ℝ →+*o s.K where
  toFun := s.real
  map_one' := (Read.real s 1).only (Read.one s)
  map_zero' := (Read.real s 0).only (Read.zero s)
  map_add' a b := (Read.real s _).only ((Read.real s a).add (Read.real s b))
  map_mul' a b := (Read.real s _).only ((Read.real s a).mul (Read.real s b))
  monotone' _ _ h := (Read.real s _).le (Read.real s _) (.of_forall fun _ => h)

theorem Read.const (s : Scale ι) (a : ℝ) : Read s (fun _ => a) (s.embed a) := real s a

theorem of_bound (s : Scale ι) {a : ℝ} (h : ∀ᶠ i in s.u, |f i| ≤ a) : ∃ x, Read s f x :=
  bounded (Read.const s a) h

theorem Read.nn {a : ℝ} (ha : 0 < a) : 0 < s.embed a := by
  have he : s.embed 0 ≤ s.embed a := s.embed.monotone' ha.le
  rw [map_zero] at he
  exact he.lt_of_ne ((map_ne_zero s.embed).mpr ha.ne').symm

theorem Read.lower (hf : Read s f x) {a : ℝ} (ha : 0 < a) (h : ∀ᶠ i in s.u, a ≤ f i) :
    0 < x := (Read.nn ha).trans_le ((Read.const s a).le hf h)

theorem Read.mono_pos (hf : Read s f x) (hg : Read s g y) (hy : 0 < y)
    (h : ∀ᶠ i in s.u, g i ≤ f i) : 0 < x := hy.trans_le (hg.le hf h)

theorem Read.half (hf : Read s f x) : Read s (fun i => f i/2) (x/2) :=
  hf.div (two s) two_ne_zero

theorem Read.four (s : Scale ι) : Read s (fun _ => 4) 4 := by simpa using nat s 4

theorem Read.ofNat (s : Scale ι) (n : ℕ) [n.AtLeastTwo] :
    Read s (fun _ => ofNat(n)) ofNat(n) := by
  have hh := nat s (OfNat.ofNat n)
  simp only [Nat.cast_ofNat] at hh
  exact hh

theorem Read.sqrt (hf : Read s f x) (h : ∀ᶠ i in s.u, 0 ≤ f i) :
    ∃ y, Read s (fun i => √(f i)) y ∧ 0 ≤ y ∧ y^2 = x := by
  obtain ⟨y,hy,he⟩ := (hf.congr (g := fun i => √(f i)^2)
    (h.mono fun _ hi => (sq_sqrt hi).symm)).of_square
  exact ⟨y,hy,hy.nonneg (.of_forall fun _ => sqrt_nonneg _),he⟩

theorem Read.top (s : Scale ι) : ∃ x, Read s s.height x ∧ ∀ c : ℝ, s.embed c < x := by
  have hm : s.Moderate s.height := by
    intro a ha
    rw [Germ.abs_def]
    apply Germ.coe_le.mpr
    filter_upwards [s.top.eventually (eventually_gt_atTop 0),
      s.top.eventually (eventually_gt_atTop (4/a^2))] with i hi hh
    change |s.height i| ≤ exp (a*s.height i)
    rw [abs_of_pos hi,show a*s.height i = a*s.height i/2+a*s.height i/2 by ring,exp_add]
    have hx : a*s.height i/2 ≤ exp (a*s.height i/2) := by
      linarith only [Real.add_one_le_exp (a*s.height i/2)]
    rw [div_lt_iff₀ (by positivity)] at hh
    linarith only [mul_lt_mul_of_pos_right hh hi,
      mul_self_le_mul_self (by positivity) hx]
  obtain ⟨x,hx⟩ := reader hm
  refine ⟨x,hx,fun c => ?_⟩
  have he := ((const s (c+1)).le hx (s.top.eventually (eventually_ge_atTop (c+1))))
  rw [map_add,map_one] at he
  exact lt_of_lt_of_le (lt_add_one _) he

end
end Tidal.Residue
