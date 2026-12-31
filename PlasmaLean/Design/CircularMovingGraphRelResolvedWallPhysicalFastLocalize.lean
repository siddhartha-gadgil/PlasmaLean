/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastUnique

/-! # Exact identification of the isotropic limit on prescribed regions -/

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
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

variable {A : Set Space} {Z : Pulse.Exterior.Profile} {V : ℝ → Cell}

theorem Chamber.local_bounded (h : Chamber d L hi) (y : Isotropic d L hi Y)
    (ref : ReferenceCell v.a (Sensors.radial _ b.box F hi) b.P 10 L Z V)
    (m : MeasurableSet A) {r : ℝ} (pr : 0 < r) (inc : A ⊆ closedBall (0:Space) r)
    (seed : ∀ᵐ z ∂Species.ν, z.1 ∈ A →
      radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) z =
        Pulse.Exterior.value Z 0 z.2)
    (t : ℝ) (p : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ z ∂Species.ν, z.1 ∈ A → Y t z = Pulse.Exterior.value Z t z.2 := by
  obtain ⟨χ,g,j⟩ := local_trial ref pr inc
  obtain ⟨a⟩ := b.source F hi
  obtain ⟨D,_,u⟩ := h.ode y a
  let B := regionalMask m
  have i : B (Y 0) = B (curve g.test 0) := by
    apply Lp.ext
    filter_upwards [regionalMask_ae m y.initial,regionalMask_ae m (curve_ae g.test 0),seed]
      with z l c a
    rw [l,c]
    by_cases q : z ∈ onException A
    · rw [indicator_of_mem q,indicator_of_mem q,a q,j 0 _ q _]
    rw [indicator_of_notMem q,indicator_of_notMem q]
  have b₁ : ContinuousOn (B ∘ Y) (Icc (0:ℝ) 10) := B.continuous.comp_continuousOn y.continuous
  have b₂ : ContinuousOn (B ∘ curve g.test) (Icc (0:ℝ) 10) :=
    (B.continuous.comp (curve_cont g.test)).continuousOn
  have q := unique_path (U:=B ∘ D) (V:=B ∘ curve g.slope_test) (a:=a) (L:=L) b₁ b₂ i
    (fun s e => ⟨B.hasFDerivAt.comp_hasDerivAt s (u s e).1,LocalRHS.restrict m (u s e).2⟩)
    (fun s e => ⟨B.hasFDerivAt.comp_hasDerivAt s (g.curve_deriv s),local_reference a ref m g j e⟩)
    t p
  change B (Y t) = B (curve g.test t) at q
  filter_upwards [regionalMask_ae m (X:=Y t) EventuallyEq.rfl,
    regionalMask_ae m (curve_ae g.test t)] with z l r u
  have z' : z ∈ onException A := u
  rw [indicator_of_mem z'] at l r
  rw [← l,q,r,j _ _ u _]

/-- With position frozen by the high-rate limit, any measurable region
which starts from a prescribed cell follows its entire evolution. There
is no inward shrinking, and no distance-to-interface hypothesis. -/
theorem Chamber.localize (h : Chamber d L hi) (y : Isotropic d L hi Y)
    (ref : ReferenceCell v.a (Sensors.radial _ b.box F hi) b.P 10 L Z V)
    (m : MeasurableSet A)
    (seed : ∀ᵐ z ∂Species.ν, z.1 ∈ A →
      radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) z =
        Pulse.Exterior.value Z 0 z.2)
    (t : ℝ) (p : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ z ∂Species.ν, z.1 ∈ A → Y t z = Pulse.Exterior.value Z t z.2 := by
  have i (n : ℕ) := h.local_bounded y ref (m.inter
    (measurableSet_closedBall (x:=(0:Space)) (ε:=(n:ℝ)+1))) (r:=(n:ℝ)+1)
    (by positivity) inter_subset_right (seed.mono (fun _ j u => j u.1)) t p
  filter_upwards [ae_all_iff.mpr i] with z g u
  obtain ⟨n,m⟩ := exists_nat_gt ‖z.1‖
  exact g n ⟨u,mem_closedBall_zero_iff.mpr (m.le.trans (le_add_of_nonneg_right zero_le_one))⟩

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
