/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyLimitMesh

/-! # Joint spacetime regularity from continuous partial derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff


namespace Limit

variable {ι : Type} [Fintype ι] {A : Coeff ι} {f : Profile ι}
variable {T C h t s : ℝ} {x y : Space} {u : ℤ → Profile ι}

variable {V R : ℝ → Space → ℝ} {L : ℝ → Space → Space →L[ℝ] ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem slab_mem (ht : |t| < T) (x : Space) :
    {z : ℝ × Space | |z.1| < T} ∈ 𝓝 (t,x) :=
  (continuous_fst.tendsto (t,x)).abs (gt_mem_nhds ht)

theorem slab_zero {Z : ℝ → Space → E}
    (c : ∀ t, |t| < T → ∀ x, ContinuousAt (Function.uncurry Z) (t,x))
    (ht : |t| < T) (x : Space) : ContDiffAt ℝ 0 (Function.uncurry Z) (t,x) :=
  contDiffAt_zero.mpr ⟨_,slab_mem ht x,fun z hz => (c _ hz z.2).continuousWithinAt⟩

def timeMap (z : ℝ) := ContinuousLinearMap.toSpanSingleton ℝ z

private theorem time_cts : Continuous timeMap :=
  ((contDiff_const (c := ContinuousLinearMap.id ℝ ℝ) (n := (1 : ℕ∞ω)) (𝕜 := ℝ)).smulRight
    contDiff_id).continuous

private theorem partial_deriv
    (dt : ∀ t, |t| < T → ∀ x, HasDerivAt (fun s => V s x) (R t x) t)
    (dx : ∀ t, |t| < T → ∀ x, HasFDerivAt (V t) (L t x) x)
    (cr : ContinuousAt (Function.uncurry R) (t,x))
    (cl : ContinuousAt (Function.uncurry L) (t,x))
    (ht : |t| < T) :
    HasFDerivAt (Function.uncurry V) ((timeMap (R t x)).coprod (L t x)) (t,x) := by
  refine (hasStrictFDerivAt_uncurry_coprod (f := V) (f₁ := fun t x => timeMap (R t x))
    (f₂ := L) ?_ ?_ (time_cts.continuousAt.comp cr) cl).hasFDerivAt
  · filter_upwards [slab_mem ht x] with z hz
    exact (dt _ hz z.2).hasFDerivAt
  · filter_upwards [slab_mem ht x] with z hz
    exact dx _ hz z.2

theorem slab_succ {n : ℕ}
    (dt : ∀ t, |t| < T → ∀ x, HasDerivAt (fun s => V s x) (R t x) t)
    (dx : ∀ t, |t| < T → ∀ x, HasFDerivAt (V t) (L t x) x)
    (cr : ∀ t, |t| < T → ∀ x, ContDiffAt ℝ (n : ℕ∞ω) (Function.uncurry R) (t,x))
    (cl : ∀ t, |t| < T → ∀ x, ContDiffAt ℝ (n : ℕ∞ω) (Function.uncurry L) (t,x))
    (ht : |t| < T) (x : Space) :
    ContDiffAt ℝ ((n : ℕ∞ω)+1) (Function.uncurry V) (t,x) := by
  rw [contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun z => (timeMap (R z.1 z.2)).coprod (L z.1 z.2),⟨_,slab_mem ht x,?_⟩,?_⟩
  · intro z hz
    exact partial_deriv dt dx (cr _ hz z.2).continuousAt (cl _ hz z.2).continuousAt hz
  · have a := (contDiffAt_const (c := ContinuousLinearMap.fst ℝ ℝ Space)).smulRight (cr t ht x)
    have b := (cl t ht x).clm_comp (contDiffAt_const (c := ContinuousLinearMap.snd ℝ ℝ Space))
    exact a.add b

end Limit
end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
