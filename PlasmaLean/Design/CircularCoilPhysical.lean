/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoilSource
public import PlasmaLean.Design.CircularCoilRealization

/-! # Recovering actual finite sums of filament fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl

open Fields Set Filter Topology Real
open scoped ContDiff

def loops (K : Set Space) [CompactSpace ↥K] (n : ℕ) (μ : ℝ) : Set (Source (Jet K n)) :=
  {s | ∃ c, ∃ ok : LoopOK K c, s = loopSource n μ c ok}

variable {K : Set Space}

theorem jet_sum {ι : Type*} [Fintype ι] (n : ℕ) (f : ι → Space → Space)
    (h : ∀ i, ∀ x ∈ K, ContDiffAt ℝ ∞ (f i) x) :
    jet K n (fun x => ∑ i, f i x) = ∑ i, jet K n (f i) := by
  funext j
  apply ContinuousMap.ext
  intro x
  have d (y) (hy : y ∈ K) : ContDiffAt ℝ ∞ (fun z => ∑ i, f i z) y :=
    ContDiffAt.sum fun i _ => h i y hy
  rw [jet_apply d, Finset.sum_apply, ContinuousMap.sum_apply,
    iteratedFDeriv_fun_sum_apply (fun i _ => (h i x x.property).of_le (by simp))]
  exact Finset.sum_congr rfl fun i _ => (jet_apply (h i) j x).symm

theorem jet_current (n : ℕ) (μ b : ℝ) (c : ℝ → Space) (ok : LoopOK K c) :
    jet K n (filamentField μ b c 0 (2*π)) = b • jet K n (filamentField μ 1 c 0 (2*π)) := by
  rw [← jet_smul n (ok.smooth μ 1) b]
  congr 1
  funext y
  simp only [filamentField, smul_smul]
  congr 1
  ring

variable [CompactSpace ↥K] {X Y : Type*} [NormedAddCommGroup Y] {n : ℕ} {μ : ℝ}
  {F : X × Jet K n → Y} {W : Set (X × Jet K n)}

theorem physical_solution (sol : FiniteSolution F (loops K n μ) W) :
    ∃ (N : ℕ) (c : Fin N → ℝ → Space) (b : Fin N → ℝ) (x : X),
      (∀ i, LoopOK K (c i)) ∧
      Pairwise (fun i j => Disjoint (range (c i)) (range (c j))) ∧
      let B := fun y => ∑ i, filamentField μ (b i) (c i) 0 (2*π) y
      (x, jet K n B) ∈ W ∧ F (x,jet K n B) = 0 := by
  obtain ⟨u,t,s,v,mem,safe,pair,evt⟩ := sol
  obtain ⟨x,b,hx,zero⟩ := evt.self_of_nhds
  choose c ok eq using mem
  let I := ↥u ⊕ ↥t
  let d := fun (i : I) z => c i z + v i
  have good (i : I) : LoopOK K (d i) := by
    apply (ok i).translate (v i)
    have hs := safe i
    rw [eq] at hs
    exact hs
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨_,d ∘ e,b ∘ e,x,fun i => good (e i),?_,?_⟩
  · intro i j ne
    have dis := pair (e.injective.ne ne)
    simp only [eq] at dis
    exact dis
  let G := fun (i : I) => filamentField μ (b i) (d i) 0 (2*π)
  change (x, jet K n (fun y => ∑ i, G (e i) y)) ∈ W ∧
    F (x,jet K n (fun y => ∑ i, G (e i) y)) = 0
  have ident : jet K n (fun y => ∑ i, G (e i) y) = ∑ i, b i • (s i).field (v i) := by
    rw [jet_sum n (fun i => G (e i)) (fun i => (good (e i)).smooth μ (b (e i)))]
    rw [e.sum_comp (fun i => jet K n (G i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [eq]
    exact jet_current n μ (b i) (d i) (good i)
  rw [ident]
  exact ⟨hx,zero⟩

end PlasmaLean.Circular.CoilControl
