import Tidal.Rival.Edge

open Set Filter Topology Real
namespace Tidal.Rival
noncomputable section
open BianchiIX Entropy Deviation Crossover

def Interior (k : ℕ) (r c : ℝ) :=
  33*r ≤ c ∧ c ≤ 1-33*r ∧ ∀ v, |v-c| ≤ 33*r → Watch.Horizon.Matches c v k

theorem interior (k : ℕ) :
    ∃ r ∈ Ioo (0:ℝ) (1/4096), ∃ c, Interior k r c := by
  obtain ⟨c,hc⟩ := Watch.moving_ae.exists
  obtain ⟨K,_,hK⟩ := hc.coarse
  obtain ⟨hp,hq⟩ := (hc.point c rfl).1
  obtain ⟨r,hr,hr'⟩ := exists_between (show (0:ℝ) <
    min (1/4096) (min (c/33) (min ((1-c)/33) (exp (-(K*(k+log (size 0))))/33))) by
    have := sub_pos.mpr hq
    positivity)
  simp only [lt_min_iff] at hr'
  exact ⟨r,⟨hr,hr'.1⟩,c,by linarith [hr'.2.1],by linarith [hr'.2.2.1],
    fun v hv => hK c rfl 0 k v (by rw [Function.iterate_zero_apply]; linarith [hr'.2.2.2])⟩

variable {x y r c : ℝ} {i k : ℕ}

/-- A different interior position in the same cylinder can keep
both histories together for as many further steps as prescribed. -/
theorem late (hx : Base x) (hy : Base y) (hj : 16 ≤ jump x i)
    (hr : 0 < r) (hc : Interior k r c)
    (hz : gaussMap^[i+1] x ∈ Ioo (c-r) (c+r))
    (hd : |x-y| ≤ 6*r*width x i)
    (hg : Alert.split Prod.fst x y (gap x y))
    (hn : Alert.split Prod.snd x y (Echo.splitAt x y)) :
    History x y i ∧ i+1+k < Echo.splitAt x y ∧ i+1+k < gap x y := by
  have hh : |x-y| < len x (i+1)/2*(32*r) := by
    have h := comparable x i
    have := mul_pos hr (len_pos x (i+1))
    linarith only [hd,mul_le_mul_of_nonneg_left h.1 hr.le,this]
  obtain ⟨v,hv,hv'⟩ := local_inverse hx.typical.1 (by positivity : 0 < 32*r)
    (by linarith [hc.1,hz.1]) (by linarith [hc.2.1,hz.2]) hh
  have ha := hc.2.2 _ (show |v-c| ≤ 33*r from abs_le.mpr
    ⟨by linarith [hv.1,hz.1],by linarith [hv.2,hz.2]⟩)
  obtain ⟨hp,he⟩ := Scale.common_prefix hy.typical.1 ha.1 hv'.symm
  rw [← he] at ha
  have hb := hc.2.2 _ (show |gaussMap^[i+1] x-c| ≤ 33*r from abs_le.mpr
    ⟨by linarith [hz.1],by linarith [hz.2]⟩)
  have h := origin hx hy hp hj
  have hu (j : ℕ) (hj : j ≤ i+1+k) : Alert.row x j = Alert.row y j := by
    by_cases hl : j ≤ i
    · exact Prod.ext (h.2 _ hl) (Streak.matching hx.typical.1 hy.typical.1 hp
        (Nat.lt_succ_of_le hl))
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j by omega)
    have hk : t ≤ k := by omega
    obtain ⟨hb₁,hb₂⟩ := hb.2 t hk
    obtain ⟨ha₁,ha₂⟩ := ha.2 t hk
    rw [Alert.row,Alert.row,Letter.bits,Letter.bits,digit,digit,
      add_comm (i+1),Function.iterate_add_apply,Function.iterate_add_apply _ t _ y]
    exact Prod.ext (hb₁.trans ha₁.symm) (hb₂.trans ha₂.symm)
  exact ⟨h,lt_of_not_ge fun h' => hn.1 (congrArg Prod.snd (hu _ h')),
    lt_of_not_ge fun h' => hg.1 (congrArg Prod.fst (hu _ h'))⟩

end
end Tidal.Rival
