import Tidal.Taub.Transverse
import Tidal.Instant.Formula

open Set Filter Topology Real
namespace Tidal.Taub
noncomputable section
open Turn Tidal.Frame
open scoped Classical Matrix

open Instant

/-! Taub and both Kasner ends for every incoming q. -/

variable {q k a b : ℝ}

theorem shape (hq : 1 < q) : Pencil.Shape q (κ q) (α q) (β q) := by
  have h := zero_lt_one.trans hq
  refine ⟨hq,by unfold κ; positivity,rfl,div_mul_cancel₀ _ h.ne',?_⟩
  unfold α β κ
  field_simp
  ring

theorem standard (h : Pencil.Shape q k a b) :
    ∃ m, Transition m q k a b ∧ m.P = 2*k ∧ m.z = 1 := by
  have ha := h.radius.trans h.gaps.2
  have he : 4*a*(1-a) = (2*k)^2 := by linear_combination 4*h.product-4*a*h.sum
  exact ⟨⟨a,2*k,0,1,ha,he,by norm_num⟩,⟨h,.inl rfl,rfl⟩,rfl,rfl⟩

theorem ends (h : Pencil.Shape q k a b) :
    ((-k)/(1+k), (a+k)/(1+k), (b+k)/(1+k)) =
      (-q/(1+q+q^2), q*(1+q)/(1+q+q^2), (1+q)/(1+q+q^2)) ∧
    (k/(1-k), (a-k)/(1-k), (b-k)/(1-k)) =
      (q/(1-q+q^2), q*(q-1)/(1-q+q^2), (1-q)/(1-q+q^2)) := by
  have hq := zero_lt_one.trans h.ordered
  have hb := (eq_div_iff hq.ne').mpr h.second
  have hn : 0 < 1-q+q^2 := by nlinarith
  have hp : 0 < 1-q/(1+q^2) := by rw [sub_pos,div_lt_one (by positivity)]; linarith
  rw [h.first,hb,← recompute h]
  simp only [Prod.mk.injEq]
  repeat' apply And.intro
  all_goals apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  all_goals field_simp
  all_goals ring

theorem end_tides (h : Pencil.Shape q k a b) :
    Cuts.pulse a b (-k) = ↑(Ranks.Kasner q) ∧
    Cuts.pulse a b k = ↑(Ranks.Kasner (q-1)) := by
  have hk := h.radius
  have ha : 0 < k+b := add_pos hk h.positive
  have hb := sub_pos.mpr h.gaps.1
  have h1 : Cuts.mu a b (-k) = (q:ℂ) := by
    have hn : -(k:ℂ)-b ≠ 0 := by exact_mod_cast (by linarith : -k-b ≠ 0)
    rw [Cuts.mu,div_eq_iff hn]
    exact_mod_cast (show -k-a = q*(-k-b) by linear_combination h.second-h.first)
  have h2 : Cuts.mu a b k = -(q:ℂ) := by
    rw [Cuts.mu,div_eq_iff (by exact_mod_cast hb.ne')]
    exact_mod_cast (show k-a = -q*(k-b) by linear_combination -h.second-h.first)
  have hi : Complex.normSq (k:ℂ) = a*b := by rw [h.product,Complex.normSq_ofReal,sq]
  have hg := h.gaps.1.trans h.gaps.2
  rw [(Cuts.geometry h.positive hg h.sum (z := -(k:ℂ)) (by simpa using hi)).2.2.2.2.2,
    (Cuts.geometry h.positive hg h.sum hi).2.2.2.2.2,h1,h2]
  simp only [Cuts.S,Cuts.value,Ranks.Kasner]
  push_cast
  constructor <;> rw [div_mul_eq_div_div] <;> ring

end
end Tidal.Taub
