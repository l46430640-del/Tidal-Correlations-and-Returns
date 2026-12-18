import Tidal.Alert.Supply

open Set Filter Topology Real
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy Crossover

variable {A C d B η x K p : ℝ} {Y : ℝ → ℝ} {D : Set ℝ}

/-- The power law alone is inconclusive on the critical line: the
same limiting fraction 1-p is compatible with indistinguishable scalars
and with a certified prediction of both positive offsets. The two
sample indices differ by at most 1+16 K log m on the same trial. -/
theorem Supply.critical (s : Supply A C d B η x K Y D) (hp : p ∈ Ioo (0:ℝ) 1) :
    let i := fun ε => lower x (m ε) (p*m ε) K-1
    let j := fun ε => upper x (m ε) (p*m ε) K
    Tendsto (fun ε => (i ε:ℝ)/m ε) (𝓝[D] 0) (𝓝 ((1-p)/h)) ∧
    Tendsto (fun ε => (j ε:ℝ)/m ε) (𝓝[D] 0) (𝓝 ((1-p)/h)) ∧
    ∀ᶠ ε in 𝓝[D] 0,
      i ε < j ε ∧ (j ε-i ε:ℝ) ≤ 1+16*K*log (m ε) ∧
      Common A C d B η x (Y ε) (p*m ε) (i ε) ∧ Band A C d B η x (Y ε) ε (p*m ε) K := by
  intro i j
  let u := fun ε => lower x (m ε) (p*m ε) K
  have hz := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp s.late
  have he : Tendsto (fun ε => log (m ε)/(p*m ε)) (𝓝[D] 0) (𝓝 0) := by
    have ha := hz.div_const p
    rw [zero_div] at ha
    exact ha.congr fun ε => by simp only [Function.comp_apply,id_eq,div_eq_mul_inv,mul_inv_rev]; ring
  have ht : ∀ᶠ ε in 𝓝[D] 0, p*m ε ≤ m ε :=
    (s.late.eventually (eventually_ge_atTop 0)).mono fun _ h => mul_le_of_le_one_left h hp.2.le
  have hm := s.late.eventually (eventually_gt_atTop 0)
  have hb : ∀ᶠ ε in 𝓝[D] 0, Band A C d B η x (Y ε) ε (p*m ε) K := by
    filter_upwards [s.bands,ht,hm,(hz.const_mul (32*K)).eventually_le_const
      (by simpa using hp.1 : 32*K*0 < p)] with ε hs hl hn hr
    simp only [Function.comp_apply,id_eq,← mul_div_assoc,div_le_iff₀ hn] at hr
    exact hs _ ⟨hr,hl⟩
  have hi (a : ℝ → ℕ) (ha : ∀ᶠ ε in 𝓝[D] 0, a ε ∈ Icc (u ε) (j ε)) :
      Tendsto (fun ε => (a ε:ℝ)/m ε) (𝓝[D] 0) (𝓝 ((1-p)/h)) := by
    have hv := (s.rate (s.late.const_mul_atTop hp.1) he ht ha).1
    have hq := (s.lifetime.div_const h).sub (hv.mul_const p)
    rw [show 1/h-1/h*p = (1-p)/h by ring] at hq
    refine hq.congr' ?_
    filter_upwards [hm] with ε hn
    have := hpos
    have := hp.1
    field_simp
    ring
  have hu : ∀ᶠ ε in 𝓝[D] 0, u ε ≤ j ε := hb.mono fun _ h => h.inside.1.trans h.inside.2
  have ht' := hi u (hu.mono fun _ h => ⟨le_rfl,h⟩)
  have hw : ∀ᶠ ε in 𝓝[D] 0, 1 ≤ u ε ∧ 2*log (m ε) ≤ i ε := by
    have hl := (hz.const_mul 2).add (s.late.const_div_atTop 1)
    filter_upwards [hl.eventually_lt ht' (by simpa using div_pos (sub_pos.mpr hp.2) hpos),
      hm,(tendsto_log_atTop.comp s.late).eventually (eventually_ge_atTop 0)] with ε h hp' hh
    simp only [Function.comp_apply,id_eq,← mul_div_assoc,← add_div,
      div_lt_div_iff_of_pos_right hp'] at h
    change 0 ≤ log (m ε) at hh
    have hu' : 1 ≤ u ε := by exact_mod_cast (show (1:ℝ) ≤ u ε by linarith)
    refine ⟨hu',?_⟩
    change 2*log (m ε) ≤ ((u ε-1:ℕ):ℝ)
    rw [Nat.cast_sub hu',Nat.cast_one]
    linarith
  refine ⟨?_,hi j (hu.mono fun _ h => ⟨h,le_rfl⟩),?_⟩
  · have hl := ht'.sub (s.late.const_div_atTop 1)
    rw [sub_zero] at hl
    refine hl.congr' ?_
    filter_upwards [hw] with ε hv
    change _ = ((u ε-1:ℕ):ℝ)/m ε
    rw [Nat.cast_sub hv.1,Nat.cast_one,sub_div]
  filter_upwards [hw,hb,hu] with ε he hb h
  have hlt : i ε < u ε := Nat.sub_lt he.1 one_pos
  refine ⟨hlt.trans_le h,?_,hb.overlap _ hlt he.2,hb⟩
  change (j ε:ℝ)-((u ε-1:ℕ):ℝ) ≤ _
  rw [Nat.cast_sub he.1,Nat.cast_one]
  linarith only [show (j ε-u ε:ℝ) ≤ 16*K*log (m ε) from hb.width]

end
end Tidal.Alert
