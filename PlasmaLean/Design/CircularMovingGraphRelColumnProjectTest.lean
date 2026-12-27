/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnDescentStopped

/-! # The three-dimensional identity required for projection to the column -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

def strip (T : ℝ) : Measure (ℝ × Space) := (volume.restrict (Ioc 0 T)).prod volume

structure Balance3 (T : ℝ) (k : ℝ × Space → ℝ) (i : Space → ℝ) (s : ℝ × Space → ℝ) : Prop where
  kinetic : Integrable k (strip T)
  initial : Integrable i
  source : Integrable s (strip T)
  eq : (∫ z, k z ∂strip T) = (∫ x, i x) + (∫ z, s z ∂strip T)

/-- Product test of time transport, free streaming, Lorentz force, and
angular generator. The fields are the planar functions evaluated at the
normal coordinate, but the particles are still the full spatial cells. -/
def transport3 (f : Species.Momentum → ℝ) (e : ℝ) (E B : Space) (ν : Fin 6 → Space → ℝ)
    (u : Cell) (ψ : ℝ × Space → ℝ) (z : ℝ × Space) :=
  integralTest f u * fderiv ℝ ψ z (1,0) +
    integralTest (fun y => fderiv ℝ ψ z (0,Kinetic.velocity y) * f y) u +
    integralTest (Kinetic.action e E B ν f) u * ψ z

/-- Local three-dimensional equation on the central disk with unrestricted
normal coordinate. The launch, fields and physical source all enter before
taking any transverse averages. -/
def Tested3 (T e L : ℝ) (d : Calibrated) (P : Parameters) (ν : Fin 6 → Space → ℝ)
    (E B : ℝ × ℝ → Space) (u₀ : ℝ → Cell) (g : Fin 6 → Spacetime → Space → ℝ) : Prop :=
  ∀ f : Species.Momentum → ℝ, Kinetic.Probe f → ∀ ψ : ℝ × Space → ℝ,
    ContDiff ℝ 1 ψ → HasCompactSupport ψ → (∀ x, ψ (T,x) = 0) →
    (∀ z, ψ z ≠ 0 → ‖lateral z.2‖ ≤ 1) →
    Balance3 T
      (fun z => -transport3 f e (E (z.1,z.2 2)) (B (z.1,z.2 2)) ν
        (cellsOf L g (WithLp.toLp 2 z)) ψ z)
      (fun x => integralTest f (u₀ (x 2)) * ψ (0,x))
      (fun z => Kinetic.sourceMoment d P f (cellsOf L g (WithLp.toLp 2 z)) * ψ z)

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
