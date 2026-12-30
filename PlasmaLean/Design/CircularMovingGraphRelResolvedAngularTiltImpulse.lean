/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltData
public import PlasmaLean.Design.CircularMovingGraphRelRetardedBalance

/-! # The shifted angular test and its derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

open RelJump

def factor (m : Fin 6 → ℝ) (i : Fin 6) (w p : Space) : ℝ :=
  1 + ⟪V (m i) p,w⟫

def axis (m : Fin 6 → ℝ) : Symbol :=
  fun i w p => factor m i w p • w

def directed (m : Fin 6 → ℝ) (b : Kernel) (ξ : ℝ) : Symbol :=
  fun i w p => b ξ i w p • axis m i w p

def flux (m : Fin 6 → ℝ) (b : Kernel) (ξ : ℝ) (w : Space) : Profile :=
  fun i p => factor m i w p * b ξ i w p

def change (m : Fin 6 → ℝ) (b : Kernel) (K : Space → ℝ)
    (t ξ : ℝ) (w : Space) : Weight :=
  fun i z => K (z.2.1 - (t-ξ-z.1) • w) * factor m i w z.2.2 *
    ((t-ξ-z.1) * deriv (fun s => b s i w z.2.2) ξ - b ξ i w z.2.2)

/-- The shift shortens the ray. Its length factor vanishes at the moving endpoint. -/
def impulse (m : Fin 6 → ℝ) (b : Kernel) (K : Space → ℝ) (f : ℝ → Total)
    (t ξ : ℝ) : ℝ :=
  ∫ w : Ray, (∫ s in (0:ℝ)..(t-ξ),
    moment (rayTest K (t-ξ) w (flux m b ξ w)) s (f s)) ∂sphereLaw

def slope (m : Fin 6 → ℝ) (b : Kernel) (K : Space → ℝ) (f : ℝ → Total)
    (t ξ : ℝ) : ℝ :=
  ∫ w : Ray, (∫ s in (0:ℝ)..(t-ξ),
    moment (light K (t-ξ) w 0 (directed m b ξ)) s (f s) +
    moment (change m b K t ξ w) s (f s)) ∂sphereLaw

def ShiftLaw (m : Fin 6 → ℝ) (b : Kernel) (K : Space → ℝ) (f : ℝ → Total)
    (t : ℝ) : Prop :=
  IntervalIntegrable (slope m b K f t) volume 0 t ∧
    (∫ ξ in (0:ℝ)..t, slope m b K f t ξ) = -impulse m b K f t 0

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
