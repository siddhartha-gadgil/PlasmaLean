/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassAllSlow

/-! # Absolute contact ceiling at high scattering for all four thermal species -/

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

variable {B : Space → Space} {k : Collar B} {U : Set Space}
    {t K C M₀ L₀ : ℝ} {R : Measure Book} {r : Measurement d}

theorem fast_upper (s : Magnetic.Ready k v ε W U M₀ w Λ b) (h : Measured r y K C)
    (obs : ObservationDomain v W w Λ A D)
    (g : Gross.Tree.Kinetic.Process D r.system i R)
    (l : 1 ≤ SI.light*Λ) (a : 1 ≤ α i.castSucc.castSucc)
    (p : 0 < L₀) (f : Rapid.Fits k L₀ (SI.light*Λ))
    (e : Rapid.Ready k i (radius b i) L₀) :
    R.real (reaching U (SI.light*Λ)) ≤
      (3*M₀*L₀*Rapid.density b i) / Real.sqrt (α i.castSucc.castSucc) * (SI.light*Λ)^2 := by
  let Z := Real.sqrt (α i.castSucc.castSucc)
  let ρ := L₀ / (Z * (SI.light*Λ))
  have z : 0 < Z := Real.sqrt_pos.mpr (one_pos.trans_le a)
  have u := one_pos.trans_le l
  have m : 0 < ρ := div_pos p (mul_pos z u)
  have j := Rapid.shrinking (α i.castSucc.castSucc) u p
  rw [Rapid.reduction,max_eq_right a] at j
  have w₀ : L₀ ≤ Z * (SI.light*Λ * ρ) := by
    rw [← mul_assoc,mul_div_cancel₀ _ (mul_pos z u).ne']
  have d : 10*ρ < k.δ := (mul_le_mul_of_nonneg_left j (by norm_num)).trans_lt f.1
  have t : 3*ρ ≤ 1/2 := (mul_le_mul_of_nonneg_left j (by norm_num)).trans f.2
  refine (Rapid.measured h s.surface.geom s.safe obs g (radius_spec h i) e l a m w₀ d).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (s.surface.thin _ ⟨mul_nonneg (by norm_num) m.le,t⟩) (pow_pos u 3).le)
      (Rapid.density_nonneg b _)).trans_eq ?_
  change (SI.light*Λ)^3 * (M₀ * (3*ρ)) * Rapid.density b i =
    3*M₀*L₀*Rapid.density b i/Z*(SI.light*Λ)^2
  unfold ρ
  field_simp

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
