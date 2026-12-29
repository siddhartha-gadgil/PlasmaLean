/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularStep

/-! # The full angular layer with the launch charge and phase data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {f g : Space → ℝ} {k : Mode} {θ : ℝ} {p : Space}

variable {a : Preparation} {c : ℝ} (x : Zone a c 1) (q : ℝ) (D : Data)


variable (ν : Fin 6 → ℝ → ℝ)

/-- The reference orbit of the actual angular jumps on all species. -/
def regularized (γ t : ℝ) (z : Flight.Species.Phase) :=
  jumpTrace (fun p => launch x q D (z.1,z.2.1,p)) (ν z.2.1) γ t z.2.2

/-- The limiting reference orbit. -/
def angular (t : ℝ) (z : Flight.Species.Phase) :=
  limitTrace (fun p => launch x q D (z.1,z.2.1,p)) (ν z.2.1) t z.2.2

theorem regularized_zero (γ : ℝ) : regularized x q D ν γ 0 = launch x q D :=
  funext fun z => evolve_zero (fun p => launch x q D (z.1,z.2.1,p))
    (fun k r => rate k (ν z.2.1 r) γ) z.2.2

theorem angular_zero : angular x q D ν 0 = launch x q D :=
  funext fun z => evolve_zero (fun p => launch x q D (z.1,z.2.1,p))
    (fun k r => level k*ν z.2.1 r) z.2.2

theorem angular_formula (t : ℝ) (z : Space) (i : Fin 6) (p : Space) :
    angular x q D ν t (z,i,p) =
      piece x q D .scalar i z p +
      Real.exp (-(2*ν i ‖p‖)*t)*piece x q D .dipole i z p +
      Real.exp (-(6*ν i ‖p‖)*t)*(piece x q D .diagonal i z p+piece x q D .mixed i z p) :=
  layer_eq _ _ _ _

theorem regularized_limit (n : ∀ i, ∀ r : ℝ, 0 ≤ r → 0 ≤ ν i r) (t : ℝ)
    (z : Flight.Species.Phase) :
    Tendsto (fun γ => regularized x q D ν γ t z) (𝓝[>] (0:ℝ)) (𝓝 (angular x q D ν t z)) :=
  step_limit _ (n _ _ (norm_nonneg _)) _

theorem regularized_ode (γ t : ℝ) (z : Space) (i : Fin 6) (p : Space) :
    HasDerivAt (fun s => regularized x q D ν γ s (z,i,p))
      (Bath.AngleTest.operator (fun p => regularized x q D ν γ t (z,i,p)) p (ν i ‖p‖) γ) t :=
  step_ode (launch_split x q D z i) (ν i) γ t p

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
