import Tidal.Scan.Spacing
import Tidal.Science.Pairing

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open scoped Classical

namespace Scan

/-- All these tests can be applied directly to two scalar time series,
without supplying their terminal times or aligning their clocks. -/
def joint (u v : ℕ → Bool) (i j : Bool) (a d n : ℕ) :=
  (n:ℝ)⁻¹ * ∑ k ∈ Finset.range n,
    if u (k+a) = i ∧ v (k+d) = j then (1:ℝ) else 0

def fraction (u v : ℕ → Bool) (n : ℕ) :=
  (∑ k ∈ Finset.range n, if u k ≠ v k then (1:ℝ) else 0)/n

def initial (u v : ℕ → Bool) := sInf {i | u i ≠ v i}

theorem agree {u v : ℕ → Bool} {n : ℕ} (h : ∀ i < n, u i = v i) : fraction u v n = 0 := by
  rw [fraction,Finset.sum_eq_zero fun k hk => if_neg (not_not.mpr
    (h k (Finset.mem_range.mp hk))),zero_div]

theorem exists_initial {u v : ℕ → Bool} (h : Tendsto (fraction u v) atTop (𝓝 (1/2))) :
    IsLeast {n | u n ≠ v n} (initial u v) := by
  have hs : {i | u i ≠ v i}.Nonempty := by
    by_contra h'
    have he : fraction u v = fun _ => 0 :=
      funext fun _ => agree fun i _ => by_contra fun hi => h' ⟨i,hi⟩
    rw [he] at h
    have := tendsto_nhds_unique h (tendsto_const_nhds (x := (0:ℝ)))
    norm_num at this
  exact ⟨Nat.sInf_mem hs,fun _ hi => Nat.sInf_le hi⟩

structure Test (D : Set ℝ) (u v : ℝ → ℕ → Bool) : Prop where
  same : u 0 = v 0
  fixed : ∀ ε ∈ D, u ε = u 0
  original : ∀ i j, Tendsto (joint (u 0) (v 0) i j 0 0) atTop (𝓝 (if i = j then 1/2 else 0))
  product : ∀ ε ∈ D, ∀ i j a d, Tendsto (joint (u ε) (v ε) i j a d) atTop (𝓝 (1/4))
  infinite : Tendsto (fun ε => limUnder atTop (fraction (u ε) (v ε))) (𝓝[D] 0) (𝓝 (1/2))
  finite : Tendsto (fun n => limUnder (𝓝[D] 0) (fun ε => fraction (u ε) (v ε) n)) atTop (𝓝 0)
  diverge : ∀ ε ∈ D, IsLeast {n | u ε n ≠ v ε n} (initial (u ε) (v ε))
  first : Tendsto (fun ε => initial (u ε) (v ε)/(log (1/ε)/Entropy.h)) (𝓝[D] 0) (𝓝 1)
  decimal : Tendsto (fun ε => initial (u ε) (v ε)/(log (1/ε)/log 10))
    (𝓝[D] 0) (𝓝 (log 10/Entropy.h))
  curve : TendstoUniformlyOn
    (fun ε n => fraction (u ε) (v ε) n - max (1-log (1/ε)/Entropy.h/n) 0 / 2)
    (fun _ => 0) (𝓝[D] 0) (Ioi 0)
  quarter : Tendsto (fun ε => fraction (u ε) (v ε) (2*initial (u ε) (v ε))) (𝓝[D] 0) (𝓝 (1/4))

variable {A C x : ℝ} {Y : ℝ → ℝ} {D : Set ℝ}
  {b : Logbook A C x} {r : ∀ ε, Logbook A C (Y ε)}

theorem test (s : Statistics D b r) (h : Quantitative D b r)
    {u v : ℝ → ℕ → Bool} (hu : ∀ ε, u ε = b.word)
    (hv : ∀ ε, ε = 0 ∨ ε ∈ D → v ε = (r ε).word) : Test D u v := by
  have hd : ∀ᶠ ε in 𝓝[D] 0, ε ∈ D := self_mem_nhdsWithin
  have he : ∀ᶠ ε in 𝓝[D] 0, fraction (u ε) (v ε) = unequal b (r ε) ∧
      initial (u ε) (v ε) = Letter.first b (r ε) := by
    filter_upwards [hd] with ε hε
    rw [hu,hv _ (.inr hε)]
    exact ⟨rfl,rfl⟩
  refine ⟨by rw [hu,hv _ (.inl rfl),s.original.bits],fun ε _ => (hu ε).trans (hu 0).symm,
    ?_,?_,h.orders.1.congr' ?_,h.orders.2.congr' ?_,?_,h.lifetime.congr' ?_,
    h.decimal.congr' ?_,h.uniform.congr ?_,h.quarter.congr' ?_⟩
  · intro i j
    rw [hu,hv _ (.inl rfl)]
    exact s.original.frequencyLimit i j
  · intro ε hε i j a d
    rw [hu,hv _ (.inr hε)]
    exact (s.changes ε hε).frequencyLimit i j a d
  · filter_upwards [he] with ε hε
    rw [hε.1]
  · filter_upwards with n
    unfold limUnder
    congr 1
    exact Filter.map_congr (he.mono fun _ hε => congrFun hε.1.symm n)
  · intro ε hε
    rw [hu,hv _ (.inr hε)]
    exact exists_initial (s.changes ε hε).mismatches
  · filter_upwards [he] with ε hε
    rw [hε.2,one_div,log_inv]
    rfl
  · filter_upwards [he] with ε hε
    rw [hε.2,one_div,log_inv]
  · filter_upwards [he] with ε hε n _
    rw [hε.1,one_div,log_inv]
    rfl
  filter_upwards [he] with ε hε
  rw [hε.1,hε.2]

end Scan

open Selection

variable {δ d C σ l c x y : ℝ} {u : Flux.Base} {D : Set ℝ} {w : ℕ → ℕ → ℝ}
  {v t : Particle.Velocity} {p : Family δ d C σ l c u D}
  {b : Logbook (u 0) C (Selection.record u l)}
  {r : ∀ ε, Logbook (u 0) C (phases u l D ε)}

/-- The two observers may choose their cut anew at every index,
independently and even after inspecting the records. -/
theorem Family.Pairing.scans (z : p.Pairing w x y v t b r)
    (left : ℝ → Axes b) (right : ∀ ε, Axes (r ε))
    (a d : ℝ → ℕ → Scan.Cut) :
    let X ε := (left ε).signal (p.world ε).g
    let Y ε := (right ε).signal (p.world ε).g
    Scan.Test D (fun ε => Scan.word (X ε) (a ε)) (fun ε => Scan.word (Y ε) (d ε)) ∧
      (∀ ε, Scan.lengths (X ε) (a ε) = b.length) ∧
      (∀ ε, ε = 0 ∨ ε ∈ D → Scan.lengths (Y ε) (d ε) = (r ε).length) := by
  exact ⟨Scan.test z.statistics z.quantitative
    (fun ε => (z.here_all ε _).bits _) (fun ε hε => (z.there_all ε hε _).bits _),
    fun ε => (z.here_all ε _).digits _,fun ε hε => (z.there_all ε hε _).digits _⟩

end
end Tidal.Letter
