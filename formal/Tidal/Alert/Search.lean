import Tidal.Alert.Band

open Set Filter Topology Real
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy Crossover
open Echo (splitAt)

variable {A C d B η x y ε K M r s : ℝ} {a j : ℕ}
  {α : Type} {f : Bool × ℕ → α}

theorem Found.finite (h : Found f r s (4*exp (-M)) j) : j < 2*⌈M⌉₊ := by
  by_contra! he
  have ht := Alert.finite (by positivity) (h.1.prefix he)
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at ht
  linarith only [ht,Nat.le_ceil M,log_pos (by norm_num : (1:ℝ) < 4),
    mul_le_mul_of_nonneg_left Entropy.log_bounds.1 (Nat.cast_nonneg (α := ℝ) ⌈M⌉₊)]

theorem accepts_finite : accepts M r s ↔
    ∃ j < 2*⌈M⌉₊, ∃ k < 2*⌈M⌉₊,
      Found Prod.fst r s (4*exp (-M)) j ∧ Found Prod.snd r s (4*exp (-M)) k :=
  ⟨fun ⟨j,k,hj,hk⟩ => ⟨j,hj.finite,k,hk.finite,hj,hk⟩,
   fun ⟨j,_,k,_,hj,hk⟩ => ⟨j,k,hj,hk⟩⟩

theorem Common.impossible (h : Common A C d B η x y M a)
    (hr : Rounded A C d B η x M a r) (hs : Rounded A C d B η y M a s) :
    ¬Found f r s (4*exp (-M)) j := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨P,hP,hr⟩ := hr
  obtain ⟨Q,hQ,hs⟩ := hs
  intro hj
  have h₁ := abs_sub_le r P w
  have h₂ := abs_sub_le w Q s
  rw [abs_sub_comm P w] at h₁
  rw [abs_sub_comm Q s] at h₂
  linarith only [hw x (by simp) _ hP,hw y (by simp) _ hQ,hr,hs,h₁,h₂,
    abs_sub_le r w s,hj.apart,exp_pos (-M)]

theorem Band.impossible (h : Band A C d B η x y ε M K)
    (hi : a < lower x (m ε) M K) (ha : 2*log (m ε) ≤ a)
    (hr : Rounded A C d B η x M a r) (hs : Rounded A C d B η y M a s) :
    ¬Found f r s (4*exp (-M)) j :=
  (h.overlap a hi ha).impossible hr hs

/-- Test consecutive pairs starting at the uncorrected clock (or the
calibration threshold). The observable stopping rule uses neither K
nor a future split position. Both certificates come from the last pair. -/
theorem Band.search (h : Band A C d B η x y ε M K) (p q : ℕ → ℝ)
    (hr : ∀ i ∈ Icc (start x (m ε) M) (upper x (m ε) M K),
      Rounded A C d B η x M i (p i) ∧ Rounded A C d B η y M i (q i)) :
    ∃ a ∈ Icc (start x (m ε) M) (upper x (m ε) M K),
      First (fun i => start x (m ε) M ≤ i ∧ accepts M (p i) (q i)) a ∧
      ∃ j k, Found Prod.fst (p a) (q a) (4*exp (-M)) j ∧
        Found Prod.snd (p a) (q a) (4*exp (-M)) k ∧
        a+j = gap x y ∧ a+k = splitAt x y ∧ 0 < j ∧ 0 < k := by
  let b := upper x (m ε) M K
  obtain ⟨hu,hv⟩ := hr b ⟨h.inside.2,le_rfl⟩
  obtain ⟨a,ha,hf⟩ := first_of_bound
    (P := fun i => start x (m ε) M ≤ i ∧ accepts M (p i) (q i))
    (b := b) (a := start x (m ε) M)
    (fun _ hi he => hi.not_ge he.1) ⟨b,le_rfl,h.inside.2,_,_,h.success _ _ hu hv⟩
  obtain ⟨_,j,k,hj,hk⟩ := hf.1
  obtain ⟨hg,hn⟩ := h.leads a ⟨h.inside.1.trans ha.1,ha.2⟩
  have hm := (Nat.le_ceil (2*log (m ε))).trans
    (Nat.cast_le.mpr ((le_max_left ..).trans ha.1))
  obtain ⟨h₁,h₂⟩ := h.check a ha.2 hm _ _ (hr a ha).1 (hr a ha).2 j k hj hk
  have := hg.early
  have := hn.early
  exact ⟨a,ha,hf,j,k,hj,hk,h₁,h₂,by omega,by omega⟩

end
end Tidal.Alert
