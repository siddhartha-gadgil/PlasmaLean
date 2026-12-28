/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEulerRigidity

/-! # Exact thermal rigidity on both moving plasma cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {T S Φ : Space ≃ₜ Space}


namespace Trial

variable {γ : ℝ}

/-- The positive pressures allow the two terms to vanish only separately. -/
theorem advected_internal_zero (a : MaterialPath (core v.R v.z) T)
    (d : MaterialPath (core v.S v.w \ core v.R v.z) S)
    (z : NullFlux (W \ core v.S v.w) Z) (gγ : 1 < γ)
    (w : Motion i o Ψ W f g V Φ) (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) :
    (advected u a d z γ).internal V μ p q = 0 ↔
      plasmaHeat (core v.R v.z) (T.trans Φ) (μ*p) γ = 0 ∧
      plasmaHeat (core v.S v.w \ core v.R v.z) (S.trans Φ) (μ*q) γ = 0 := by
  rw [advected_internal u a d z γ w]
  exact add_eq_zero_iff_of_nonneg
    (a.plasmaHeat_nonneg w.map (inner_side v) (mul_pos pm pp).le gγ)
    (d.plasmaHeat_nonneg w.map (middle_side u) (mul_pos pm pq).le gγ)

/-- Unit density up to each boundary in its own material coordinates. -/
theorem advected_unit (a : MaterialPath (core v.R v.z) T)
    (d : MaterialPath (core v.S v.w \ core v.R v.z) S)
    (z : NullFlux (W \ core v.S v.w) Z) (gγ : 1 < γ)
    (w : Motion i o Ψ W f g V Φ) (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) :
    (advected u a d z γ).internal V μ p q = 0 ↔
      EqOn (density (T.trans Φ)) (fun _ => 1) (closure (Φ '' core v.R v.z)) ∧
      EqOn (density (S.trans Φ)) (fun _ => 1)
        (closure ((Φ '' core v.S v.w) \ (Φ '' core v.R v.z))) := by
  rw [advected_internal_zero u a d z gγ w pm pp pq,
    a.heat_zero_closed w.map (inner_side v) (Euler.regular_core v) (mul_pos pm pp) gγ,
    d.heat_zero_closed w.map (middle_side u) (Euler.regular_annulus u) (mul_pos pm pq) gγ,
    image_sdiff Φ.injective]

/-- Equivalently both full material maps preserve volume pointwise up to
their respective boundaries. -/
theorem advected_jacobian (a : MaterialPath (core v.R v.z) T)
    (d : MaterialPath (core v.S v.w \ core v.R v.z) S)
    (z : NullFlux (W \ core v.S v.w) Z) (gγ : 1 < γ)
    (w : Motion i o Ψ W f g V Φ) (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) :
    (advected u a d z γ).internal V μ p q = 0 ↔
      (∀ x ∈ closure (core v.R v.z), (fderiv ℝ (T.trans Φ) x).det = 1) ∧
      (∀ x ∈ closure (core v.S v.w \ core v.R v.z), (fderiv ℝ (S.trans Φ) x).det = 1) := by
  rw [advected_internal_zero u a d z gγ w pm pp pq,
    a.heat_zero_jacobian w.map (inner_side v) (Euler.regular_core v) (mul_pos pm pp) gγ,
    d.heat_zero_jacobian w.map (middle_side u) (Euler.regular_annulus u) (mul_pos pm pq) gγ]

end Trial

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
