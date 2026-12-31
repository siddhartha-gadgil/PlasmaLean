/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOpeningCurrent
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveClearing

/-! # Physical free-field limits with arbitrary neutron scattering -/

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

variable {K t : ℝ} {Z : Species.Phase → ℝ}
namespace Wave
open Onset

theorem charged_measured (h : Chamber d L hi) (f : Charged.Controlled d L hi) (p : 0 < η) :
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
    ∀ {K} (r : Physical d L hi α K),
    ∀ t ∈ Icc (0:ℝ) 10, Approx r t η := by
  let E := scale (electricUnit ε) readE
  let B := scale (magneticUnit ε) readB
  let C := 1 + Real.sqrt E + Real.sqrt B
  have c : 1 ≤ C := (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
    (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have i := zero_lt_one.trans_le c
  obtain ⟨H,q,g⟩ := charged_all_time h f (div_pos p i)
  refine ⟨H,q,?_⟩
  intro α n hα K r t u
  have l : ‖discrepancy r t‖ ≤ η/C := g α n hα r t u
  have a (x : ℝ) (q : 0 ≤ x) (j : Real.sqrt x ≤ C) : x * ‖discrepancy r t‖^2 ≤ η^2 := by
    rw [← Real.sq_sqrt q,← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_right j (norm_nonneg _)).trans ((le_div_iff₀' i).mp l)) 2
  obtain ⟨⟨m,n⟩,⟨y,z⟩⟩ := conversions r u
  refine ⟨l.trans (div_le_self p.le c),m,y,n.trans (a _ (scale_nonneg ..) ?_),
    z.trans (a _ (scale_nonneg ..) ?_)⟩
  · exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (Real.sqrt_nonneg B))
  exact le_add_of_nonneg_left (by positivity)

/-- A single threshold works at every time and for every cleared
detector. Only the fixed coil contribution survives on such a detector. -/
theorem charged_clearing (h : Chamber d L hi) (f : Charged.Controlled d L hi) (p : 0 < η) :
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
    ∀ {K} (r : Physical d L hi α K),
      ∀ t ∈ Icc (0:ℝ) 10, Approx r t η ∧
        ∀ D ⊆ cleared d t, Quiet r D t η := by
  obtain ⟨H,q,g⟩ := charged_measured h f p
  refine ⟨H,q,?_⟩
  intro α n hα K r t i
  exact ⟨g α n hα r t i,fun _ a => (g α n hα r t i).quiet i.1 a⟩

end Wave
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
