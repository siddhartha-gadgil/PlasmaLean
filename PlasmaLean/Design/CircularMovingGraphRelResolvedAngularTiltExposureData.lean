/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumSpecies

/-! # A tritium orbit and its inhomogeneous current correction -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure


abbrev PhaseHilbert := Lp ℝ 2 Species.ν

def primary (y : ℝ) (i : Fin 6) := if i = 1 then y else 0

def pack (f : Species.Phase → ℝ) : PhaseHilbert :=
  if h : MemLp f 2 Species.ν then h.toLp f else 0

def data (f : Species.Phase → ℝ) : Species.Total :=
  if h : MemLp f 1 Species.ν then h.toLp f else 0

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)

def orbit (_d : BalancedPulse b W S w Λ L F hi rate) (s : ℝ) : Species.Phase → ℝ :=
  angular x (chargeUnit ε) (J.state w Λ (S (w/Λ)))
    (fun i r => primary 1 i/r^3) s

def resting (_d : BalancedPulse b W S w Λ L F hi rate) (z : Species.Phase) :=
  if z.2.1 = 1 then
    piece x (chargeUnit ε) (J.state w Λ (S (w/Λ))) .scalar 1 z.1 z.2.2
  else launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) z

def drive (f : Species.Phase → ℝ) : Species.Phase → ℝ :=
  collision (d₀.evolution.run 0).source 0 (data f) -
    advect (chargeUnit ε) 0 (LaunchStress.magnetic v w Λ) f

def source (s : ℝ) : PhaseHilbert := pack (drive d₀ (orbit d₀ s))

def finalSource : PhaseHilbert := pack (drive d₀ (resting d₀))

def rateMask (L s : ℝ) (y : Species.Momentum) :=
  if y.1 = 1 ∧ 0 < ‖y.2‖ ∧ ‖y.2‖ ≤ L then Real.exp (-(2/‖y.2‖^3)*s) else 0

def inverseMask (L : ℝ) (y : Species.Momentum) :=
  if y.1 = 1 ∧ ‖y.2‖ ≤ L then ‖y.2‖^3/2 else 0

def slowMask (y : Species.Momentum) := if y.1 = 1 then (0:ℝ) else 1

def read (q L : ℝ) (w : Species.Momentum → ℝ) (X : PhaseHilbert) : MaxwellGroup.State :=
  toCurrent q L (fun z => w z.2 * X z)

def static (q L : ℝ) := read q L (inverseMask L)

def correction {P H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (slow : P →L[ℝ] H) (fast : ℝ → P →L[ℝ] H) (G : ℝ → P) (s : ℝ) :=
  ∫ u in Ioc 0 s, (slow (G u) + fast (s-u) (G u))

def response {P H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (slow : P →L[ℝ] H) (fast : ℝ → P →L[ℝ] H) (G : ℝ → P) (s : ℝ) :=
  (2/s^2) • ∫ t in Ioc 0 s, correction slow fast G t

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
