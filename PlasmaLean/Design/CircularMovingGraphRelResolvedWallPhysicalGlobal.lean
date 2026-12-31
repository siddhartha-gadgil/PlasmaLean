/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalSupport
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltObserved
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltBudget
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltSupply

/-! # The same measured pulse as a free all-space SI evolution -/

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
variable {D U : Set Space} {i : Fin 4} {E P : Measure Book}
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

/-- Free-space thermal readings of the same evolution. In particular the
density and gated source use the very same physical cells as in the
vessel. The auxiliary all-space extension imposes no wall condition. -/
structure Global (r : Measurement d) (s : SI.System univ) : Prop where
  thermal : Spatial.Thermal s v.a.p b.P r.cells
  rate_eq : ∀ i, s.ν i = fun t => α i.castSucc.castSucc / t^3
  fields : ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ a ∂volume,
    let Y := forced (field v d.width d.length) (fun q => -d.evolution.J q) t (Spatial.back a)
    s.E t a = electricUnit ε • readE Y ∧
    s.B t a = magneticUnit ε • (readB Y + v.H (Dilation.back (SI.light*Λ) a))

variable {r : Measurement d} {s : SI.System univ}

/-- Both measured representatives give the same forces inside the
physical vessel up to spatial null sets, at every measured time. -/
theorem Global.agree (g : Global r s) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ a ∂volume, Dilation.back (SI.light*Λ) a ∈ v.W →
      s.E t a = r.system.E t a ∧ s.B t a = r.system.B t a := by
  filter_upwards [g.fields t ht,r.fields t ht] with a h k u
  exact ⟨h.1.trans (k u).1.symm,h.2.trans (k u).2.symm⟩

/-- A global SI representative with an explicitly chosen chamber.
Agreement holds for every time including both endpoints. -/
theorem global_system (r : Measurement d) {G R K : ℝ}
    (o : Observed univ (field v d.width d.length) (v.H ∘ Dilation.back Λ) d.evolution.J K)
    (ho : o.Every) (f : Spatial.Profiles v.a.p b.P r.cells (b.P.A+10*b.N) G R)
    (pd : 0 < R) (sd : Sample.Singular R (fun i t => α i/t^3)) :
    ∃ s : SI.System univ, Global r s ∧ ∀ i, (s.u i).R = R := by
  refine ⟨system o f pd sd r.traces,⟨Spatial.thermal o f pd sd r.traces,fun _ => rfl,?_⟩,
    fun _ => rfl⟩
  intro t ht
  have m : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
  filter_upwards [m.ae (ho t ht)] with a h
  obtain ⟨e,j⟩ := h (mem_univ _)
  dsimp only
  rw [system_E,system_B,e,j,Function.comp_apply,CompleteRun.scale_back]
  exact ⟨rfl,rfl⟩

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
