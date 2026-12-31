/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOccupySquare

/-! # From phase error to actual cell mass in small patches -/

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

namespace Occupy
open scoped Pointwise
open WallDiffusion

variable {A B D U : Set Space} {i : Fin 4} {t K : ℝ} {n : Space}

theorem projection (X : RelJump.Square) (i : Fin 4) (u : MeasurableSet U)
    (p : volume U ≠ ⊤) (b : volume B ≠ ⊤)
    (l : ∀ᵐ z : Space, z ∈ U →
      0.0005 ≤ ∫ q in B, X (z,i.castSucc.castSucc,q)) :
    0.0005 * volume.real U ≤
      ∫ q in U ×ˢ B, Angular.slot X i.castSucc.castSucc q := by
  have r := rectangle (Lp.memLp X) i.castSucc.castSucc p b
  unfold IntegrableOn at r
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at r ⊢
  rw [integral_prod _ r, mul_comm,← smul_eq_mul,← setIntegral_const]
  refine integral_mono_ae (integrableOn_const p) r.integral_prod_left ?_
  filter_upwards [ae_restrict_mem u,ae_restrict_of_ae l] with z a w
  exact w a

theorem actual (r : Physical d L hi α K) (X : RelJump.Square) (i : Fin 4)
    (u : MeasurableSet U) (p : volume U ≠ ⊤) (b : volume B ≠ ⊤)
    (l : ∀ᵐ z : Space, z ∈ U →
      0.0005 ≤ ∫ q in B, X (z,i.castSucc.castSucc,q))
    {G : Species.Phase → ℝ} (err : Bound ((Mild.marked Charged.slots).indicator (G - ⇑X)) η)
    (m : ∀ᵐ z, ∀ᵐ y ∂Species.μ, G (z,y) = r.cells t z y)
    {P : ℝ} (pj : 0 < P) (big : volume.real B ≤ 0.0002 * P)
    (small : η^2 * P ≤ 0.0002 * volume.real U) :
    0.0003 * volume.real U ≤
      ∫ z in U, ∫ q in B, r.cells t z (i.castSucc.castSucc,q) := by
  let j := i.castSucc.castSucc
  let E := (Mild.marked Charged.slots).indicator (G - ⇑X)
  have a := projection X i u p b l
  have e := absorb err j p b pj big small
  have y := rectangle (Lp.memLp X) j p b
  have w := rectangle err.mem j p b
  have k : IntegrableOn (fun q => Angular.slot X j q + Angular.slot E j q) (U ×ˢ B) :=
    y.add w
  refine le_trans (b := ∫ q in U ×ˢ B, Angular.slot X j q + Angular.slot E j q) ?_ ?_
  · rw [integral_add y w]
    change -(0.0002 * volume.real U) ≤ ∫ q in U ×ˢ B, Angular.slot E j q at e
    dsimp only [j] at *
    linarith only [a,e]
  unfold IntegrableOn at k
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at k ⊢
  rw [integral_prod _ k]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae m] with x hx
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (species_ae hx j)] with q hq
  have f : (x,j,q) ∈ Mild.marked Charged.slots := by
    change i.castSucc.castSucc ≠ 5
    fin_cases i <;> norm_num
  change X (x,j,q) + E (x,j,q) = r.cells t x (j,q)
  rw [show E (x,j,q) = G (x,j,q) - X (x,j,q) from indicator_of_mem f _, ← hq]
  ring

end Occupy

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
