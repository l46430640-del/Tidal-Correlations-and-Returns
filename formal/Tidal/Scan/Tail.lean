import Tidal.Scan.Delay

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical Matrix

namespace Scan
variable {A C x : ℝ} {Y : ℝ → ℝ} {D : Set ℝ}
  {b : Logbook A C x} {r : ∀ ε, Logbook A C (Y ε)}
  {u v : ℝ → ℕ → Bool} {m : ℕ}

theorem Later.test (p : Later D b r m u v) (s : Statistics D b r) (h : Quantitative D b r)
    (hp : D ⊆ Ioi 0) : Test D u v := by
  have hle := nhdsWithin_mono 0 hp
  have ht : Tendsto (fun ε => log (1/ε)) (𝓝[D] 0) atTop := by
    simpa only [one_div,log_inv] using! Crossover.m_top.mono_left hle
  have ratio (a c : ℝ) (ha : 0 < a)
      (ht' : Tendsto (fun ε => Letter.first b (r ε)/(log (1/ε)/a)) (𝓝[D] 0) (𝓝 c)) :
      Tendsto (fun ε => initial (u ε) (v ε)/(log (1/ε)/a)) (𝓝[D] 0) (𝓝 c) := by
    have hh := ht'.sub ((tendsto_const_nhds (x := (m:ℝ))).div_atTop (ht.atTop_div_const ha))
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [p.start h] with ε he
    rw [← he,Nat.cast_add,add_div,add_sub_cancel_right]
  have hf := ratio Entropy.h 1 Entropy.hpos (by
    simpa only [one_div,log_inv,Crossover.horizon,Crossover.m] using h.lifetime)
  have hh (ε) (he : ε ∈ D) : Tendsto (fraction (u ε) (v ε)) atTop (𝓝 (1/2)) := by
    obtain ⟨hu,hv⟩ := p ε (.inr he)
    rw [hu,hv]
    exact fraction_tail m (s.changes ε he).mismatches
  obtain ⟨hu,hv⟩ := p 0 (.inl rfl)
  refine ⟨by rw [hu,hv,s.original.bits],fun ε he => (p ε (.inr he)).1.trans hu.symm,
    ?_,?_,?_,h.orders.2.congr' ?_,fun ε he => exists_initial (hh ε he),hf,
    ratio _ _ (log_pos (by norm_num)) h.decimal,p.curve h,?_⟩
  · intro i j
    rw [hu,hv]
    exact joint_tail m (s.original.frequencyLimit i j)
  · intro ε he i j a d
    obtain ⟨hu',hv'⟩ := p ε (.inr he)
    rw [hu',hv']
    exact joint_tail m ((s.changes ε he).frequencyLimit i j a d)
  · apply tendsto_nhds_of_eventually_eq
    filter_upwards [self_mem_nhdsWithin] with ε he using (hh ε he).limUnder_eq
  · filter_upwards with n
    unfold limUnder
    congr 1
    exact Filter.map_congr ((p.equal h n).mono fun _ he => he.2.symm)
  let N ε := 2 * initial (u ε) (v ε)
  let t (ε : ℝ) := log (1/ε)/Entropy.h
  have hN : Tendsto (fun ε => N ε/t ε) (𝓝[D] 0) (𝓝 2) := by
    simpa only [N,t,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc,mul_one] using hf.const_mul 2
  have hz : Tendsto (fun ε => fraction (u ε) (v ε) (N ε) - max (1-t ε/N ε) 0/2)
      (𝓝[D] 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (p.curve h) _ hδ,
      hN.eventually_const_lt two_pos] with ε h₀ h₁
    rw [dist_comm]
    exact h₀ _ (Nat.pos_of_ne_zero fun he => by simp [he] at h₁)
  have hl := (((hN.inv₀ two_ne_zero).const_sub 1).max (tendsto_const_nhds (x := (0:ℝ)))).div_const 2
  have hs := hz.add hl
  rw [show (0:ℝ) + max (1-(2:ℝ)⁻¹) 0 /2 = 1/4 by norm_num] at hs
  simpa only [inv_div,sub_add_cancel] using hs

end Scan

end
end Tidal.Letter
