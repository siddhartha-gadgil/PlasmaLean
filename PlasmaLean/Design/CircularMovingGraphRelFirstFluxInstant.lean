/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxMotionError

/-! # Controlling the average outward transfer by initial translations -/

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

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

variable {g : Space → ℝ} {v : Space} {r s t : ℝ}


def translationRate (g : Space → ℝ) (T : ℝ) (v : Space)
    (ρ : ℝ → Space → ℝ) := (testMass g ρ 0 - testMass (shift g T v 0) ρ 0) / T

theorem Probes.instant (a : Probes D) (l : T ∈ Ioc (0:ℝ) 1)
    (f : Frame W T H (a.g T) v) (p : Balance W H M ρ S J)
    (sub : D ⊆ W) (n : 0 ≤ K)
    (m : ∀ u ∈ Icc 0 H, ∀ᵐ x ∂volume.restrict W, ‖J u x - ρ u x • v‖ ≤ K) :
    |exported D ρ S T / T - translationRate (a.g T) T v ρ| ≤
      4*a.C*K + 4*a.C*(T*‖v‖)*M + M*(a.C*T^2) + 2*M*a.C*T := by
  have z : (0:ℝ) ∈ Icc 0 H := ⟨le_rfl,p.duration⟩
  have e (t : ℝ) (u : t ∈ Icc 0 H) :=
    a.probe_error (Y:=ρ) l sub p.pos (p.density t u).1 (p.density t u).2
  have i := e 0 z
  have j := e T f.ready
  have k := f.transport p (p.source_int a.regular sub z f.ready)
    (a.residual l f p sub n m)
  rw [shift_end,abs_le] at k
  rw [Real.norm_eq_abs,abs_le] at i j
  rw [translationRate,← sub_div,abs_div,abs_of_pos l.1,div_le_iff₀ l.1,abs_le,exported]
  constructor <;> linarith only [i,j,k]

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
