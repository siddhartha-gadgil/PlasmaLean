/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBundleResponse

/-! # Retuning the pressure solution after disk averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

variable {K : Set Space} [CompactSpace ↥K] {X Y : Type*} [NormedAddCommGroup Y]
  {n : ℕ} {μ : ℝ} {V : Submodule ℝ (Jet K n)} {F : X × V → Y} {W : Set (X × V)}

theorem bundle_solution (incl : loopSpan K n μ ≤ V) (cl : IsClosed (V : Set (Jet K n)))
    (sol : FiniteSolution F (circles incl) W) :
    ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ i, (m i).Clear K ρ) ∧
        Pairwise (fun i j => Disjoint ((m i).tube ρ) ((m j).tube ρ)) ∧
        ∃ (b : Fin N → ℝ) (x : X) (z : V), (x,z) ∈ W ∧ F (x,z) = 0 ∧
          (z : Jet K n) = ∑ i, b i • (m i).meanJet K n μ ρ := by
  obtain ⟨u,t,s,v,mem,safe,pair,evt⟩ := sol
  choose c ok eq rd using mem
  let I := ↥u ⊕ ↥t
  let d := fun (i : I) z => c i z + v i
  have hs (i : I) : v i ∈ (restrictedSource incl (c i) (ok i)).clearance := by
    rw [← eq]
    exact safe i
  have good (i : I) : LoopOK K (d i) := (ok i).translate _ (hs i)
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  choose m line using fun i => ((rd i).translate (v i)).mount
  have valid (i : I) : LoopOK K (m i).line := (line i) ▸ good i
  have sep : Pairwise (fun i j => Disjoint (range (m (e i)).line) (range (m (e j)).line)) := by
    intro i j ne
    have dis := pair (e.injective.ne ne)
    simp only [eq] at dis
    rw [← line,← line]
    exact dis
  have clear := clearance_all (m := m ∘ e) (fun i => valid (e i)) sep
  have all : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ i, (m i).Clear K ρ := by
    filter_upwards [clear] with ρ h i
    simpa using h.1 (e.symm i)
  have lim : Tendsto (fun ρ => fun i => (m i).response incl cl ρ)
      (𝓝[>] 0) (𝓝 (fun i => (s i).field (v i))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    have target : ((s i).field (v i) : Jet K n) =
        jet K n (filamentField μ 1 (m i).line 0 (2*π)) := by
      rw [eq,restricted_field incl _ _ (hs i),← line]
    rw [target]
    exact ((m i).limit (valid i) n μ).congr' (all.mono fun _ h =>
      ((m i).response_eq incl cl (h i)).symm)
  refine ⟨_,m ∘ e,fun i => valid (e i),?_⟩
  filter_upwards [clear,lim.eventually evt,all] with ρ hc h ha
  obtain ⟨x,b,hx,hz⟩ := h
  refine ⟨hc.1,hc.2,b ∘ e,x,∑ i, b i • (m i).response incl cl ρ,hx,hz,?_⟩
  change V.subtypeL (∑ i, b i • (m i).response incl cl ρ) =
    ∑ i, b (e i) • (m (e i)).meanJet K n μ ρ
  rw [map_sum,e.sum_comp (fun i => b i • (m i).meanJet K n μ ρ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  exact congrArg (b i • ·) ((m i).response_eq incl cl (ha i))

end PlasmaLean.Circular.CoilControl
