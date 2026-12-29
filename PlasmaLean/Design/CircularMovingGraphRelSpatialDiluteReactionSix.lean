/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionThermal

/-! # One six-species law in metres, seconds and unrestricted momentum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute


open Rel.Transfer
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace ReactionLaw

/-- Six distributional equations on the same physical fields. Fast
helium uses the same force as thermal helium. Neutrons are neutral. -/
def Six (U : Set Space) (k : ℝ) (b : Calibrated) (P : Parameters)
    (f : ℝ → Space → Phase) (E B : ℝ → Space → Space) (α : Fin 6 → ℝ) :=
  let A := fun (i : Fin 4) t x => SI.force (SI.charge i) i (E t x) (B t x)
  (∀ i : Fin 4, Equation U k b P f i.castSucc.castSucc (A i) (SI.speed i)
    (α i.castSucc.castSucc / k)) ∧
  Equation U k b P f 4 (A 3) (restoreVelocity (Rel.Average.V (masses 4))) (α 4/k) ∧
  Equation U k b P f 5 0 (restoreVelocity (Rel.Average.V (masses 5))) (α 5/k)

variable {τ b c ε tol : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)

/-- The two daughter populations use exactly the same local density
and controller as the thermal particles. -/
theorem six {k : ℝ} (q : 0 < k) (p : ∀ j, 0 ≤ α j) :
    Six (region k (Dilation.back (SI.light*Λ) ⁻¹' d.W)) k d.a.p P (distribution k r.cells)
      (field k r.system.E) (field k r.system.B) α := by
  obtain ⟨u,v,g,h⟩ := Device.daughter_equations r p
  have e := daughter q g
  rw [← acceleration_eq] at e
  have n := daughter q h
  have z : pull k k⁻¹ (0 : PhaseMoment.Field Space) = 0 := by
    funext t x p
    simp [pull]
  rw [z] at n
  have m := model d.a.p P q r.certified.thermal
  exact ⟨fun i => thermal q m i (r.certified.rate_eq i),e,n⟩

end ReactionLaw

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
