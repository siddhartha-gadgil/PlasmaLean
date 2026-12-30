/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceTube

/-! # Removing the branch winding on the supporting caps of a shell -/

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


namespace Sensor
open Real Forms Contract

namespace Collar
open Design.RationalStellarator Newton
open scoped Manifold

variable {R z S w : ℝ → ℝ → ℝ} {K : Plane → Space} {P : Plane → ℝ}
variable {Ω : Set Space} {G Y : Space → Space} {a b c r s κ ξ η : ℝ}

variable {X : Plane → Space} {t x : ℝ} {Θ : ℝ → ℝ → ℝ}

theorem polar_gauge (k : EmbeddedTorus R z) (p : ∀ x y, 0 < R x y)
    (j : PoloidalAngle R z (fun _ => 1) (fun _ => 0) Θ)
    (vac : VacuumField Ω G) (sub : range (Forms.torusMap R z) ⊆ Ω)
    (tr : WindingTrace (Forms.torusMap R z) X t x r b)
    (val : ∀ q, G (Forms.torusMap R z q) = tr.X q) :
    ∃ W : Set Space, IsOpen W ∧ range (Forms.torusMap R z) ⊆ W ∧
      ∀ e : Space, ‖e‖ = 1 → Cuts (Forms.torusMap R z) (adjusted G tr.c) W e := by
  have o := vac.isOpen.inter toroidal_vacuum.isOpen
  have h : VacuumField (Ω ∩ Design.RationalStellarator.domain) (adjusted G tr.c) :=
    (vac.mono o inter_subset_left).sub
      ((toroidal_vacuum.mono o inter_subset_right).smul tr.c)
  have m : range (Forms.torusMap R z) ⊆ Ω ∩ Design.RationalStellarator.domain := by
    rintro _ ⟨q,rfl⟩
    exact ⟨sub (mem_range_self q),chart_domain p q⟩
  apply compact_cuts
  intro e n
  obtain ⟨a,σ,⟨q,hi⟩,cut⟩ := cap_cut n j
  let U := fun q => tr.F q - tr.c * q.2 - (2*π*b)*branch Θ σ q
  have u : Periodic U := by
    constructor
    · intro l v
      simp only [U,tr.fx,(branch_increment j σ l v).1]
      ring
    intro l v
    simp only [U,tr.fu,(branch_increment j σ l v).2]
    ring
  apply local_cuts k h m u hi
  intro y l
  have d := subtract_longitude k p (shell_gauge tr val y) tr.c
  unfold LocalGauge at *
  refine (d.sub_const ((2*π*b)*branch Θ σ y)).congr_of_eventuallyEq ?_
  filter_upwards [branch_local j.continuous (cut y l)] with w z
  unfold U
  rw [z]

end Collar

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
