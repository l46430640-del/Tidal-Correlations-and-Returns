import Tidal.Science.Invariant

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! The full causal future of the first arc, including every relay,
has the same metric for every amplitude. -/

open Domain Selection Tidal.Data Weaver
namespace Family
variable {δ d C σ l c x ε η : ℝ} {u : Flux.Base} {D : Set ℝ}
  (p : Family δ d C σ l c u D) {a q : Point}

theorem clear (hx : x ∈ Data.first d) (h : p.communicates ε (u 0,x) q) :
    u 0 ≤ q.1 ∧ Clear 1 (margin d) q := by
  have w := p.window ε
  have ht := launch_T p.experiment.base.1
  have hs : Clear 1 (margin d) (u 0,x) := by
    simp only [Clear,one_mul]
    linarith [p.setup.arcs.upper hx,p.setup.small]
  exact (Causal.preserves (p := (u 0,x)) w.controlled w.sign w.small ht.le hs h c w.match_on).imp_left ht.ge.trans

theorem fixed (ht : u 0 ≤ q.1) (hq : Clear 1 (margin d) q) (ε η : ℝ) :
    (p.world ε).g.state (radius q) = (p.world η).g.state (radius q) := by
  obtain ⟨T,y⟩ := q
  let o := (p.f 0).o
  obtain ⟨t,ha,rfl⟩ := covers o ((launch_T p.experiment.base.1).le.trans ht)
  have hs : strip o 1 (margin d) t y := by
    unfold strip Data.budget
    change 3*margin d+reach (o.T t) < 1*sin y at hq
    have hb : reach (o.T o.a) < margin d := (p.window ε).small
    linarith only [hq,hb,reach_pos (o.T t)]
  exact ((p.window ε).match_on t ha y hs).trans ((p.window η).match_on t ha y hs).symm

theorem shield (hx : x ∈ Data.first d) (h : p.communicates ε (u 0,x) q) :
    ∀ᶠ y : Point in 𝓝 q, u 0 ≤ y.1 → ∀ η ξ : ℝ,
      Vacuum.eval (p.world η).g (radius y) = Vacuum.eval (p.world ξ).g (radius y) := by
  have ho : IsOpen {y : Point | Clear 1 (margin d) y} := by
    unfold Clear reach
    exact isOpen_lt (by fun_prop) (by fun_prop)
  filter_upwards [ho.mem_nhds (p.clear hx h).2] with y hy ht η ξ
  funext w
  rw [← Vacuum.values_eq (p.world η).regular (radius_pos _),
    ← Vacuum.values_eq (p.world ξ).regular (radius_pos _),p.fixed ht hy η ξ]

private theorem relay (hx : x ∈ Data.first d) (h : p.communicates ε (u 0,x) a)
    (hs : Domain.connected (p.world ε).space a q) (η : ℝ) :
    Domain.connected (p.world η).space a q := by
  induction hs with
  | refl => exact .refl
  | @tail b q hb hq ih =>
    obtain ⟨ht,θ,hθ,hi,hf⟩ := hq
    refine .tail ih ⟨ht,θ,?_,hi,hf⟩
    intro T hT
    have hh : p.communicates ε (u 0,x) (T,θ T) :=
      Relation.ReflTransGen.trans h (Causal.include_path (.tail hb ⟨hT.1,θ,
        fun _ hv => hθ _ (Icc_subset_Icc_right hT.2 hv),hi,rfl⟩))
    obtain ⟨ha,hc⟩ := p.clear hx hh
    obtain ⟨v,he,hd,hv⟩ := hθ T hT
    refine ⟨v,he,hd,?_⟩
    change normSq T ((p.world η).g.state (radius (T,θ T))) v ≤ 0
    rw [p.fixed ha hc η ε]
    exact hv

theorem transfer (hx : x ∈ Data.first d) (h : p.communicates ε (u 0,x) q) (η : ℝ) :
    p.communicates η (u 0,x) q := by
  induction h with
  | refl => exact .refl
  | @tail b q hb hq ih =>
    refine .tail ih ?_
    rcases hq with ⟨T,θ,i,j,hr,ha,he,hi,hf⟩|hq
    · left
      refine ⟨T,θ,i,j,⟨hr.order,hr.time,hr.angle,?_⟩,ha,he,hi,hf⟩
      filter_upwards [hr.causal] with t ht hu
      have hh : p.communicates ε (u 0,x) (T t,θ t) :=
        .tail hb (.inl ⟨T,θ,i,t,hr.prefix hu,ha,rfl,hi,rfl⟩)
      obtain ⟨v,hv,hx',hn,hd⟩ := ht hu
      refine ⟨v,hv,hx',hn,?_⟩
      rw [(p.shield hx hh).self_of_nhds (p.clear hx hh).1 η ε]
      exact hd
    exact .inr (p.relay hx hb hq η)

theorem identical (hx : x ∈ Data.first d) (ε η : ℝ) :
    p.communicates ε (u 0,x) = p.communicates η (u 0,x) := by
  ext q
  exact ⟨fun h => p.transfer hx h η,fun h => p.transfer hx h ε⟩

end Family

end
end Tidal.Letter
