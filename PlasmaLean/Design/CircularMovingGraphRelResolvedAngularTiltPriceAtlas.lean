/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPricePatch

/-! # Gluing exact vacuum primitives on a whole supporting cap -/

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

/-- The unwrapped primitive may fail to be regular away from the
prescribed cap. Local exact potentials have matching constants on
the torus. Taking half balls forces them to agree on overlaps. -/
theorem atlas (k : EmbeddedTorus R z) (h : VacuumField Ω G)
    (s : range (Forms.torusMap R z) ⊆ Ω) (p : Periodic P) (A : Set Plane)
    (a : ∀ q ∈ A, ∀ᶠ y in 𝓝 q, LocalGauge (Forms.torusMap R z) G P y) :
    ∃ f : Space → ℝ, ∀ q ∈ A,
      ∀ᶠ y in 𝓝 (Forms.torusMap R z q), HasFDerivAt f (innerSL ℝ (G y)) y := by
  let K (q : A) := Forms.torusMap R z q
  choose r l f d e using fun q : A => gauge_patch k h s p (a q q.property)
  let E (q : A) := ball (K q) (r q / 2)
  have small (q : A) : E q ⊆ ball (K q) (r q) :=
    ball_subset_ball (half_le_self (l q).le)
  have agree (q w : A) (b : r q ≤ r w) {y : Space} (i : y ∈ E q) (j : y ∈ E w) :
      f q y = f w y := by
    have x : K q ∈ ball (K q) (r q) ∩ ball (K w) (r w) := by
      refine ⟨mem_ball_self (l q),mem_ball.mpr ?_⟩
      have i' := mem_ball.mp i
      have j' := mem_ball.mp j
      rw [dist_comm y] at i'
      linarith only [i',j',b,dist_triangle (K q) y (K w)]
    refine overlap (isOpen_ball.inter isOpen_ball)
      ((convex_ball _ _).inter (convex_ball _ _)) (G:=G)
      (fun _ b => d q _ b.1) (fun _ b => d w _ b.2)
      x ⟨small q i,small w j⟩ ?_
    exact (e q _ x.1).trans (e w _ x.2).symm

  let F := fun y => if w : ∃ q : A, y ∈ E q then f w.choose y else 0
  have eq (q : A) : EqOn F (f q) (E q) := by
    intro y i
    have w : ∃ q : A, y ∈ E q := ⟨q,i⟩
    rw [show F y = _ from dite_eq_left w]
    rcases le_total (r w.choose) (r q) with b|b
    · exact agree _ _ b w.choose_spec i
    exact (agree _ _ b i w.choose_spec).symm
  refine ⟨F,?_⟩
  intro q i
  let x : A := ⟨q,i⟩
  filter_upwards [ball_mem_nhds (K x) (half_pos (l x))] with y j
  exact (d x _ (small x j)).congr_of_eventuallyEq
    ((eventually_mem_set.mpr (isOpen_ball.mem_nhds j)).mono fun _ m => eq x m)

end Collar

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
