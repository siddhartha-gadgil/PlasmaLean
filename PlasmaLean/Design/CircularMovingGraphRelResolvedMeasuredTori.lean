/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMeasuredFields
public import PlasmaLean.Design.CircularMovingGraphRelSpatialPersistent

/-! # Two marked tori for the SI fields that enter the kinetic equations -/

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


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}

open Forms Contract
variable {r : Measurement d}

theorem si_back_map (Λ : ℝ) (R z : ℝ → ℝ → ℝ) (a : AnglePoint) :
    Spatial.back (torusMap ((SI.light*Λ) • R) ((SI.light*Λ) • z) a) =
      torusMap (Λ • R) (Λ • z) a := by
  simp only [torusMap_dilate,Spatial.back,mul_smul,inv_smul_smul₀ light_pos.ne']

/-- At every time, with the actual representative used in the weak
Lorentz force, and for every pair of meridional loop markings. -/
theorem ExactFields.transform (h : ExactFields r K) (pe : 0 < ε)
    (q : ToriClear v W w Λ) (t φ ψ : ℝ) :
    let D := SI.light*Λ
    EmbeddedCurrentFreeTransform (permeability ε) (r.system.B t)
      {⟨D • v.pair.R,D • v.pair.z,v.u₁.ι,φ⟩,
       ⟨D • v.pair.S,D • v.pair.w,v.u₂.ι,ψ⟩} 0 (1/3) := by
  intro D
  have a := Amplitude.transform
    (fun μ p => dilate_transform (d.transform q t μ φ ψ p) light_pos) pe
  simp only [smul_smul] at a
  apply transform_local a
  intro s i x
  have eq : EqOn (magneticUnit ε • (fun z => d.magneticAt t (SI.light⁻¹ • z)))
      (r.system.B t) (Spatial.back ⁻¹' shield v W w Λ) := by
    intro z hz
    rw [Pi.smul_apply,(h.fixed t z (Or.inr hz)).2]
    exact congrArg (fun e => magneticUnit ε • e) (d.quiet_fields t hz).2
  apply eq.eventuallyEq_of_mem
  apply (shield_open.preimage (show Continuous Spatial.back by unfold Spatial.back; fun_prop)).mem_nhds
  rcases i with rfl|i
  · rw [mem_preimage,si_back_map]
    exact (q.first (mem_range_self x)).2
  have e : s = ⟨D • v.pair.S,D • v.pair.w,v.u₂.ι,ψ⟩ := i
  subst s
  rw [mem_preimage,si_back_map]
  exact (q.second (mem_range_self x)).2

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
