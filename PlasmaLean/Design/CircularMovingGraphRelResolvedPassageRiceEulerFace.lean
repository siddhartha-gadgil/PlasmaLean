/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerFlow

/-! # The signed one-sided surface law for each tensor test -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

variable {k : Preparation} {B : Set Space} {χ : ℕ → Space → ℝ}
  {U : Transition.Jet Kinetic.State}

def faceWeight (x : Zone k c 1) (X : Gross.Angle → Space) (i : Fin 4)
    (z : Incident) : ℝ :=
  Gross.density x i z.1 * ‖Gross.normal X z.2‖

theorem faceWeight_cont (x : Zone k c 1) (i : Fin 4) (s : ContDiff ℝ 2 X) :
    Continuous (faceWeight x X i) :=
  ((Gross.density_cont x i).comp continuous_fst).mul
    (((Gross.normal_cont s).comp continuous_snd).norm)

theorem angles_le : Gross.angles ⊆ angularCell :=
  Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

theorem incident_int {K : Set (ℝ × Space)} (h : IsCompact K) {g : Incident → ℝ}
    (c : Continuous g) : IntegrableOn g (K ×ˢ Gross.angles) :=
  (c.continuousOn.integrableOn_compact
    (h.prod (show IsCompact angularCell from isCompact_Icc.prod isCompact_Icc))).mono_set
    (Set.prod_mono_right angles_le)

theorem incident_eq {K : Set (ℝ × Space)} (h : IsCompact K) {g : Incident → ℝ}
    (c : Continuous g) :
    (∫ z in K ×ˢ Gross.angles, g z) = ∫ t in K, ∫ q in Gross.angles, g (t,q) := by
  have a := incident_int h c
  rw [Measure.volume_eq_prod] at a ⊢
  exact setIntegral_prod _ a

/-- The cutoff gradient has a genuine signed trace against each jet.
No identification of the possibly discontinuous paths with a normal
velocity on the surface enters the Eulerian limit. -/
theorem Chart.boundary_limit (j : Chart A X) (l : Window A B χ)
    (r : Measurement d) (h : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (q : B ⊆ protectedSI v W w Λ) (g : B ⊆ D)
    (m : U ∈ tests r.system i) (σ : ℝ) :
    Tendsto (fun n => -σ * ∫ s, flow i (χ n) U s ∂Kinetic.occupied D r.system i 0 10) atTop
      (𝓝 (∫ z in block x i ×ˢ Gross.angles,
        faceWeight x X i z * (j.speed i σ z * U.1 (Chart.mark X z)))) := by
  have a := (l.flow_limit j.reg r h reg q g m).const_mul (-σ)
  have c : Continuous (fun z => faceWeight x X i z * (j.speed i σ z * U.1 (Chart.mark X z))) :=
    (faceWeight_cont x i j.smooth).mul (j.speed_cont.mul
      ((value_smooth m).continuous.comp j.mark_cont))
  rw [incident_eq (block_compact x i) c]
  convert a using 2
  rw [neg_mul_neg,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [integral_const_mul]
  dsimp only [gradientRead]
  rw [j.gauss _ (restriction_smooth m t),← integral_neg,← integral_const_mul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  dsimp only [faceWeight,Chart.speed,restriction,Chart.mark]
  ring

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
