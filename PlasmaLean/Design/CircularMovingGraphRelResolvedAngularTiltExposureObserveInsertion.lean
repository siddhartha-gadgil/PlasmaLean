/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveSlow

/-! # Inserting the undamped tritium term into the trial current -/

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


namespace Observe

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {a : Rates} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
  {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

open Discrepancy.Comparison

variable {G : Species.Phase → ℝ}

theorem retain_pack (g : Profile (fun _ => G)) :
    retain (pack G) = pack (remove G) := by
  apply Lp.ext
  filter_upwards [retain_ae (pack G),pack_ae (g.test 0).mem,
    pack_ae ((remove_profile g).test 0).mem] with z h i j
  rw [h,j,remove,remove,i]

theorem insert_pack (h : Profile X) (g : Profile (fun _ => G)) (s : ℝ) :
    pack (replace X G s) = pack (replace X 0 s) + s • (pack G - retain (pack G)) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (pack (replace X 0 s)) (s • (pack G - retain (pack G))),
    Lp.coeFn_smul s (pack G - retain (pack G)),Lp.coeFn_sub (pack G) (retain (pack G)),
    retain_ae (pack G),pack_ae (g.test 0).mem,pack_ae ((replace_profile h g).test s).mem,
    pack_ae ((replace_profile h (G:=0) profile_zero).test s).mem] with z i j k l m u v
  rw [i,Pi.add_apply,j,Pi.smul_apply,k,Pi.sub_apply,l,remove,u,v,m,replace,replace]
  split <;> simp

end Observe


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
