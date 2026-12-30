/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMeasurements
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionNominal

/-! # Two daughter equations for the smooth pulse in physical units -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


open Gross.Tree Gross.Splice Gross.Windows Gross.Join Gross.Clock Gross.Cone Gross.Current
  Gross.Action Gross.Marks
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Dilute Dilute.ReactionLaw

variable {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

theorem Measurement.reads_fast (r : Measurement d) :
    Reads (Dilation.back (SI.light*Λ) ⁻¹' v.W) 4 (r.system.u 3).A
      (charges (chargeUnit ε) 4) (Resolved.field v d.width d.length)
      (v.H ∘ Dilation.back Λ) d.evolution.J := by
  refine ⟨(r.system.u 3).acceleration,fun _ h => force_radius r.system 3 h,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have sm : QuasiMeasurePreserving (fun x : Space => SI.light • x) volume volume :=
    Measure.quasiMeasurePreserving_smul volume Spatial.light_pos.ne'
  filter_upwards [sm.ae (r.fields t ⟨ht.1.le,ht.2⟩)] with z h hz p
  have q := h hz
  dsimp only at q
  rw [r.system.acceleration,q.1,q.2,Spatial.acceleration]
  have h₁ : Spatial.back (SI.light • z) = z := inv_smul_smul₀ Spatial.light_pos.ne' _
  rw [← CompleteRun.scale_back,h₁]
  rfl

theorem Measurement.daughters (r : Measurement d) (pos : ∀ i, 0 ≤ α i) :
    ∃ h n : Cuts.Capped (Dilation.back (SI.light*Λ) ⁻¹' v.W),
      Daughter h v.a.p b.P r.cells 4 (r.system.u 3).A (α 4) ∧
      Daughter n v.a.p b.P r.cells 5 0 (α 5) := by
  obtain ⟨u,h⟩ := observe_daughter r.traces pos b.box r.reads_fast
  obtain ⟨n,k⟩ := observe_daughter r.traces pos b.box (W := Dilation.back (SI.light*Λ) ⁻¹' v.W)
    (i:=5) reads_neutral
  exact ⟨u,n,h,k⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
