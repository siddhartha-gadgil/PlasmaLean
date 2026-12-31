/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryDiffObserved

/-! # Spatial diffusivity windows and continuity of the prediction -/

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


namespace Inventory
open scoped Pointwise
open WallDiffusion

variable {A D : Set Space} {i : Fin 4} {t K : ℝ}

theorem cut_bound {u : Space → ℝ} (m : MemLp u 2 volume)
    (a : MeasurableSet A) (v : volume A ≠ ⊤) :
    |∫ z in A, u z| ≤ √(volume.real A) * √(∫ z, u z ^ 2) := by
  let h := A.indicator (fun _ => (1:ℝ))
  have l : MemLp h 2 volume := memLp_indicator_const _ a.nullMeasurableSet _ (Or.inr v)
  let f := m.toLp u
  let g := l.toLp h
  have eq : ⟪g,f⟫ = ∫ z in A, u z := by
    rw [L2.inner_def,← integral_indicator a]
    apply integral_congr_ae
    filter_upwards [l.coeFn_toLp,m.coeFn_toLp] with z k e
    change ⟪l.toLp h z, m.toLp u z⟫ = _
    rw [k,e]
    by_cases p : z ∈ A <;> simp [p,h]
  have q : ‖f‖ = √(∫ z, u z ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg f),← real_inner_self_eq_norm_sq,L2.inner_def]
    apply congrArg Real.sqrt
    apply integral_congr_ae
    filter_upwards [m.coeFn_toLp] with z e
    simp [f,e,sq]
  have r : ‖g‖ = √(volume.real A) := by
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg g),← real_inner_self_eq_norm_sq,L2.inner_def]
    apply congrArg Real.sqrt
    rw [← setIntegral_one_eq_measureReal,← integral_indicator a]
    apply integral_congr_ae
    filter_upwards [l.coeFn_toLp] with z k
    by_cases p : z ∈ A <;> simp [g,k,h,p]
  rw [←eq,← q,← r]
  exact abs_real_inner_le_norm g f

theorem predicted_space (h : Chamber d L hi) (y : Isotropic d L hi Y)
    (ht : t ∈ Icc 0 10) (i : Fin 4) :
    MemLp (fun x => ∫ p : Space, Y t (x,i.castSucc.castSucc,p) * diffusivity i p)
      2 volume := by
  obtain ⟨U,u,a⟩ := h.full y ht
  have b : ∀ᵐ z ∂Species.ν, z.2.2 ∉ closedBall (0:Space) L → Y t z = 0 := by
    filter_upwards [u,a] with z q n o
    exact q.symm.trans (n o)
  have p : Bound (⇑(Y t)) (Angular.size (Y t)) := ⟨Lp.memLp _,le_rfl⟩
  apply (Charged.moment_bound p (test_mem (diff_cont i) L i.castSucc.castSucc)).1.ae_eq
  filter_upwards [Onset.sections p.mem, Measure.ae_ae_of_ae_prod b] with x m q
  exact read_test (diff_cont i) i.castSucc.castSucc m q

theorem predicted_time (z : Cuts.Regular D) (h : Chamber d L hi)
    (y : Isotropic d L hi Y) (i : Fin 4) :
    ContinuousOn (fun t => diffSlice (window D) i (Y t)) (Icc (0:ℝ) 10) := by
  obtain ⟨o⟩ := diff_detectors (window_open z).measurableSet (window_finite z) L
  exact ((o i).op.continuous.comp_continuousOn y.continuous).congr
    (fun _ u => diff_value (o i) h y u)

end Inventory

end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
