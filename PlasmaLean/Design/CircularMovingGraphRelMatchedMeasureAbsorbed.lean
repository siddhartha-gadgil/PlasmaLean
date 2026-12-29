/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureMargin
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureJoint
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSetupPaid

/-! # Ten-second gain after charging all six launch stocks and actual preparation loss -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}
open Rel.Kernel.Local.Reaction
open Rel.Transfer.Sensors (shift)
open Flight MaxwellGroup RelJump
variable {P : Rel.Kernel.Local.Reaction.Parameters} {s : Rel.Transfer.Sensors}
  {P₀ R N Q A B δ : ℝ} {k : MaxwellGroup.Kernel}
  {pw : 0 < w} {pl : 0 < Λ} {p : (0:ℝ) ≤ 10}
  {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
  {V : ℝ → Cell}


open Average (Spacetime)
open Pulse.Discrepancy
open LaunchCap

open Pulse.Transport Pulse.Every
open Column.Sheet
open Stability (slabMeasure homogeneous slab_finite homogeneous_lp expanded AtTime CellsClose)
variable {D₀ : Set Space} {U : ℝ → Space → Cell}

open Column SheetRun
open Rel.Transfer (Sensors)
variable {M F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
  {W : Set Space} {S₀ : ℝ → Ray.MatrixField} {b₀ : Family J x e M 10}

open Rel.Transfer PhaseData

variable (g : Radials b₀ y L hi)
variable (d : BalancedPulse b₀ W S₀ w Λ L F hi rate)
variable {t : ℝ}


include g in
theorem Radials.absorbed (tr : Trace d.profile d.evolution U)
    (h : Compared U x y Λ (C*Λ^2))
    (l : threshold x y C (eventPrice b₀ hi) < Λ) :
    Stability.Absorbed Λ U (Stability.released v.v Λ v.a.p b₀.P U 10) :=
  (Setup.budget (d:=d) tr).gain (g.gain d tr h l)

include g in
theorem Radials.paid_gain (tr : Trace d.profile d.evolution U)
    (h : Compared U x y Λ (C*Λ^2))
    (l : threshold x y C (eventPrice b₀ hi) < Λ) :
    16.398 < 17589 * Fusion.keV *
      (10^20 * (Cuts.SI.light*Λ)^3 * Stability.released v.v Λ v.a.p b₀.P U 10) /
      (Setup.kinetic U + ∫ z, Setup.localLoss U z) := by
  rw [(Setup.budget (d:=d) tr).calibrated d.length]
  exact (g.absorbed d tr h l).gain

/-- Constants and length thresholds are common to all rates, all
fitted stresses and all choices of simultaneous physical time traces. -/
theorem Radials.performance (g : Radials b₀ y L hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 0 < w → ∀ᶠ Λ : ℝ in atTop,
      ∀ {W : Set Space} {S₀ : ℝ → Ray.MatrixField} {rate : Fin 6 → ℝ → ℝ}
        (d : BalancedPulse b₀ W S₀ w Λ L F hi rate), Sample.Singular L rate →
        ∀ U, Trace d.profile d.evolution U →
          Compared U x y Λ (C*(w+14)*Λ^2) ∧ FieldsCompared d (C*(w+14)*Λ^2) ∧
          Stability.Absorbed Λ U (Stability.released v.v Λ v.a.p b₀.P U 10) := by
  obtain ⟨C,p,h⟩ := g.joint
  refine ⟨C,p,?_⟩
  intro w pw
  filter_upwards [h w pw,eventually_gt_atTop (threshold x y (C*(w+14)) (eventPrice b₀ hi))]
    with Λ j l
  intro W S₀ rate d sg U tr
  obtain ⟨i,k⟩ := j d sg U tr
  exact ⟨i,k,g.absorbed d tr i l⟩

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
