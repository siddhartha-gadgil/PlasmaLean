/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureBlend
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureReach
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularAnnulus

/-! # Ridge polynomials with smooth spatial coefficients on compact phase subsets -/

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


open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}

namespace PolynomialPackets


structure Coeff where
  val : Fin 6 → Space → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (val i)

def Coeff.prod (f g : Coeff) : Coeff :=
  ⟨fun i x => f.val i x * g.val i x,fun i => (f.smooth i).mul (g.smooth i)⟩

variable (K : Set Species.Phase)

def coeff (a : Coeff) : C(K,ℝ) :=
  ⟨fun z => a.val z.val.2.1 z.val.1,
    (phase_continuous (F:=fun z => a.val z.2.1 z.1)
      (fun i => (a.smooth i).continuous.comp continuous_fst)).comp continuous_subtypeVal⟩

def linear (b : Space) : C(K,ℝ) := ⟨fun z => ⟪z.val.2.2,b⟫,by fun_prop⟩

def generators : Set C(K,ℝ) := {f | ∃ a b, ∃ n : ℕ, f = coeff K a * linear K b ^ n}

def span : Submodule ℝ C(K,ℝ) := Submodule.span ℝ (generators K)

def limits : Submodule ℝ C(K,ℝ) := (span K).topologicalClosure

theorem member (a : Coeff) (b : Space) (n : ℕ) :
    coeff K a * linear K b ^ n ∈ span K :=
  Submodule.subset_span ⟨a,b,n,rfl⟩

theorem one_mem : (1 : C(K,ℝ)) ∈ limits K := by
  let a : Coeff := ⟨fun _ _ => 1,fun _ => contDiff_const⟩
  have t := member K a 0 0
  rw [pow_zero,mul_one] at t
  exact (span K).le_topologicalClosure t

theorem linear_add (b c : Space) (r : ℝ) :
    linear K (b+r • c) = linear K b + r • linear K c := by
  ext z
  simp [linear,inner_add_right,real_inner_smul_right]

theorem derivative_in [CompactSpace K] {φ : ℝ → C(K,ℝ)} {y : C(K,ℝ)}
    (a : ∀ t, φ t ∈ span K) (g : HasDerivAt φ y 0) : y ∈ limits K := by
  apply (span K).isClosed_topologicalClosure.mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope.mp g)
  filter_upwards with t
  rw [slope_def_module]
  exact (span K).le_topologicalClosure ((span K).smul_mem _ ((span K).sub_mem (a t) (a 0)))

end PolynomialPackets

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
