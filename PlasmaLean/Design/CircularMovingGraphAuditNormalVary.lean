/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalModels

/-! # Continuous incident variations without any jet norm hypothesis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric

namespace TraceAudit
open Stress Fields.CylAlgebra TraceProduct ShapeAudit CircleAudit
open scoped Classical

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}
variable [CompactSpace ↥K] {n : ℕ} {μ l p q : ℝ} {j : loopSpan K n μ}

abbrev Operator (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] :=
  G →L[ℝ] VectorModes

theorem Base.vary (base : Base i o U V K F G H) (lift : Deformation i o K L D)
    (away : circle 0 ∉ L) (pl : 0 < l) :
    ∃ (g : X K → HarmonicSide (core o.R o.z)ᶜ) (T : SurfacePair → Operator (X K)),
      ContDiffAt ℝ 1 T 0 ∧
      (∀ w, MemLp (g w).Y 2 (volume.restrict (core o.R o.z)ᶜ)) ∧
      (∀ w r, ∃ y, fderiv ℝ o.toTestFace.map r y =
        (l⁻¹ • value w + (g w).Y) (o.toTestFace.map r)) ∧
      (∀ w r, tr.field r (T 0 w) = (l⁻¹ • value w + (g w).Y) (o.toTestFace.map r)) ∧
      ∀ᶠ x in 𝓝 (0 : SurfacePair), ∀ w : X K, ExteriorTrace l (code w)
        (o.normalChart (synthesis 19 x.2)) (fun r => tr.field r (T x w)) := by
  let : CompleteSpace (X K) := (CircleAudit.closed (K := K)).completeSpace_coe
  let Q := fun z : X K => l⁻¹ • value z
  have vac (z) : VacuumField (interior K) (Q z) := (value_vacuum z).smul l⁻¹
  have obs (x) (hx : x ∈ interior K) : ∃ R : X K →L[ℝ] Space, ∀ z, R z = Q z x := by
    let y : ↥K := ⟨x,interior_subset hx⟩
    refine ⟨l⁻¹ • ((ContinuousMap.evalCLM ℝ y).comp (X K).subtypeL),fun z => ?_⟩
    exact congrArg (l⁻¹ • ·) (value_at z y).symm
  obtain ⟨g,mg,reg,curl,div,point,tan⟩ :=
    incident_background i o base.oi base.oo base.dom.co base.nest base.inside Q vac obs
  obtain ⟨T,ct,t0,response⟩ := normal_incident_family i o lift away base.dom base.oi base.oo
    base.nest base.inside (fun z => Q z + (g z).Y) reg curl point tan code Q
      (fun z => (vac z).contDiffOn)
      (fun z x m => ⟨(vac z).curl_eq_zero x m,(vac z).div_eq_zero x m⟩)
      (fun z y => by
        change jetValue (code z) y = l • l⁻¹ • value z y
        rw [code_eval,value_at,smul_inv_smul₀ pl.ne'])
      (fun z => ⟨g z,mg z,fun _ _ => rfl⟩) div
  exact ⟨g,T,ct,mg,tan,t0,response⟩

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
