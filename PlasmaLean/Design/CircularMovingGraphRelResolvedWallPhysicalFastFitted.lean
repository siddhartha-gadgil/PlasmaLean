/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastUnique
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFrequency

/-! # Accuracy in phase norm of each available radial trial -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

theorem Chamber.tracking (h : Chamber d L hi) (y : Isotropic d L hi Y) :
    ∃ D ≥ (1:ℝ), ∀ {η : ℝ} {χ : Weight}, 0 < η → LocalError d L hi η χ →
      ∀ t ∈ Icc (0:ℝ) 10, Bound (⇑(Y t) - eval χ t) (η * D) := by
  obtain ⟨K,p,k⟩ := h.controlled.pair h.populated
  refine ⟨1 + K + K,by linarith,?_⟩
  intro η χ l j t m
  obtain ⟨ψ,q,u⟩ := y.approximate η l
  have z := (u t m).add (bound_of_dist (curve_ae q.trial.test t) (curve_ae j.trial.test t)
    (k l l q j t m))
  rw [sub_add_sub_cancel] at z
  exact z.mono (le_of_eq (by ring))

theorem LocalRHS.norm {a : TrialSource b hi} {k : ℝ} (e : CostAt b L hi k)
    {U D : RelJump.Square} (f : LocalRHS a L s U D) : ‖D‖ ≤ k * ‖U‖ := by
  have z (X : RelJump.Square) : regionalMask MeasurableSet.empty X = 0 := by
    refine Lp.ext ((regionalMask_ae MeasurableSet.empty (X:=X) (EventuallyEq.refl _ _)).trans ?_)
    simpa [onException] using! (Lp.coeFn_zero ℝ 2 Species.ν).symm
  simpa only [z,sub_zero] using f.lipschitz e (f.restrict MeasurableSet.empty)

/-- Starting the comparison at the end of the initial layer costs at
most the sum of the approximation error and a term linear in time. -/
theorem Chamber.track (h : Chamber d L hi) (y : Isotropic d L hi Y) :
    ∃ D ≥ (1:ℝ), ∀ {η : ℝ} {χ : Weight}, 0 < η → LocalError d L hi η χ →
      ∀ t ∈ Icc (0:ℝ) 10, Bound (⇑(Y t) - eval χ t) (η * D) ∧
        Bound (eval χ t - radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))))
          ((η+t) * D) := by
  obtain ⟨D,p,g⟩ := h.tracking y
  obtain ⟨a⟩ := b.source F hi
  obtain ⟨K,q,k⟩ := costAt b L hi
  obtain ⟨V,_,u⟩ := h.ode y a
  obtain ⟨C,sc⟩ := isCompact_Icc.exists_bound_of_continuousOn y.continuous
  let A := max D (K*C)
  have ld : D ≤ A := le_max_left _ _
  refine ⟨A,p.trans ld,?_⟩
  intro η χ l j t ht
  have m := (g l j t ht).mono (mul_le_mul_of_nonneg_left ld l.le)
  refine ⟨m,?_⟩
  suffices dist (Y t) (Y 0) ≤ t*A by
    have z := m.swap.add (bound_of_dist (u:=Y t) EventuallyEq.rfl y.initial this)
    rw [sub_add_sub_cancel,← add_mul] at z
    exact z
  rcases ht.1.eq_or_lt with c|c
  · simp [← c]
  have z : ∀ᶠ r in 𝓝[>] (0:ℝ), ‖Y t - Y r‖ ≤ A*(t-r) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds c)]
      with r hr lt
    have i : Ico r t ⊆ Ioo (0:ℝ) 10 := fun s hs => ⟨lt_of_lt_of_le hr hs.1,hs.2.trans_le ht.2⟩
    refine norm_image_sub_le_of_norm_deriv_right_le_segment (f':=V)
      (y.continuous.mono (Icc_subset_Icc (le_of_lt hr) ht.2))
      (fun s hs => (u _ (i hs)).1.hasDerivWithinAt)
      (fun s hs => ?_) t ⟨le_of_lt lt,le_rfl⟩
    exact (LocalRHS.norm k (u _ (i hs)).2).trans
      ((mul_le_mul_of_nonneg_left (sc _ (Ioo_subset_Icc_self (i hs))) q).trans
        (le_max_right ..))
  have r : Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 (Y 0)) := by
    apply (y.continuous 0 (left_mem_Icc.mpr (by norm_num))).mono_of_mem_nhdsWithin
    exact mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 10 by norm_num))))
      (fun r v => ⟨le_of_lt v.1,le_of_lt v.2⟩)
  rw [dist_eq_norm,mul_comm]
  simpa using le_of_tendsto_of_tendsto (r.const_sub (Y t)).norm
    (show Continuous (fun s => A*(t-s)) by fun_prop).continuousWithinAt z

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
