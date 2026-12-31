/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapBarrier

/-! # A relative upper bound on the mass of an exterior transition cap -/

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
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual
open Forms
namespace Cap
variable {O : Set Space} {d n₀ : ℝ} {z₀ y₀ p n : Space} {h q₀ B t ξ : ℝ} {b : Surface O} {f : Space → ℝ} {V : Space → Space}

theorem Geometry.volume_bound (g : Geometry O f z₀ p n r t L) (h : MeasurableSet O)
    (i : 0 < t) :
    fraction r O z₀ ≤
      Real.pi * Mollifier.factor / (1.996*t) * Real.exp (-Cap.depth t) / (Cap.depth t)^4 := by
  let d := Cap.depth t
  have q : 0 < d := depth_pos g.depth
  let a := 2*t*d^2
  let b₀ := 0.998*d^2
  have m : 0 < a := by unfold a; positivity
  have k : 0 < b₀ := by unfold b₀; positivity
  obtain ⟨v,w⟩ := cover_shift g.unit m k g.radius p
  let C := Mollifier.factor/r^3 * Real.exp (-d)
  have pos : 0 < C := mul_pos (div_pos factor_pos (pow_pos g.radius 3)) (Real.exp_pos _)
  have l := v.const_mul C
  have s := setIntegral_mono_on (Mollifier.shift g.radius z₀).integrableOn l.integrableOn h g.below
  refine s.trans ((setIntegral_le_integral l (ae_of_all _ (fun y =>
    mul_nonneg pos.le (cover_nonneg _ _ _ _)))).trans_eq ?_)
  rw [integral_const_mul,w]
  have j := g.radius
  change C * (r^3*(Real.pi/b₀ * a⁻¹)) = Real.pi * Mollifier.factor /
    (1.996*t) * Real.exp (-d) / d^4
  unfold a b₀ C
  field_simp
  ring

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
