/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyFamilyExterior

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorConeSolutions

/-! # Global uniqueness from the compact symmetric energy estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

open Limit

variable {Ω ι : Type} [Fintype ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}
variable {R T C t s : ℝ} {x y : Space} {f : Profile ι} {w : Word}

namespace Batch

open GraphMetric.WallPath.Nonlinear.Evolution.Interior

variable {K : Set Space} {M : Option (Fin 3) → ℝ × Space → Matrix ι ι ℝ}
    {W : ℝ × Space → ι → ℝ} {d L : ℝ}

/-- The difference of two equal launches is supported in the compact
coefficient region. The energy and its current thus have ambient zero
extensions there. -/
theorem zero_relative (k : IsCompact K)
    (r : Cone.Relative M W (Icc 0 T ×ˢ K) d L)
    (init : ∀ x, W (0,x) = 0)
    (z : ∀ t ∈ Icc 0 T, ∀ x ∉ K, W (t,x) = 0) (ht : t ∈ Icc 0 T) (x : Space) :
    W (t,x) = 0 := by
  by_cases m : x ∈ K
  · obtain ⟨c,s⟩ := r.estimate k
    have e (a) (ha : a ∈ Icc 0 T) : EqOn (Cone.energy M W a) 0 Kᶜ := by
      intro y hy
      simp [Cone.energy,z a ha y hy]
    have v (a) (ha : a ∈ Icc 0 T) : EqOn (Cone.flux M W a) 0 Kᶜ := by
      intro y hy
      ext
      simp [Cone.flux,Cone.current,z a ha y hy]
    have q (a) (ha : a ∈ Icc 0 T) : ContDiff ℝ 1 (Cone.flux M W a) := by
      apply contDiff_iff_contDiffAt.mpr
      intro y
      by_cases hy : y ∈ K
      · exact s.flux a ha y hy
      exact (contDiffAt_const (c := (0:Space))).congr_of_eventuallyEq
        (k.isClosed.isOpen_compl.eventually_mem hy |>.mono fun _ h => v a ha h)
    have f (a) (ha : a ∈ Icc 0 T) : Continuous (Cone.energy M W a) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      by_cases hy : y ∈ K
      · have h : ContDiffAt ℝ 1 (Cone.energy M W a) y :=
          (s.smooth a ha y hy).comp y (contDiffAt_const.prodMk contDiffAt_id)
        exact h.continuousAt
      exact (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
        (k.isClosed.isOpen_compl.eventually_mem hy |>.mono fun _ h => e a ha h)
    have i : EqOn (Cone.energy M W 0) 0 K := by
      intro y _
      simp [Cone.energy,init]
    have g := Cone.vanishing k i s.smooth q v s.growth f e s.nonneg ht x
    by_contra ne
    exact ((mul_pos r.positive (sq_pos_of_pos (norm_pos_iff.mpr ne))).trans_le
      (r.lower (t,x) ⟨ht,m⟩)).ne' g
  · exact z t ht x m

end Batch

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
