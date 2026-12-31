/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronRelease

/-! # Ballistic separation for nested emission and receiving regions -/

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

namespace Ballistic
open Pulse.Sample MaxwellGroup
variable {φ : Point → ℝ} {t T K : ℝ} {Z V : ℝ → RelJump.Square}

namespace Passage
variable {A : Set Space} {q : Space → ℝ} {R : Cloud}

open Charged
variable {r : Physical d L hi α K} {D : ℝ} {U : Set Space}

def separated (U A : Set Space) (δ : ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∉ A, 0.184 * δ ≤ dist x y

variable {δ : ℝ}

theorem retained (b : separated U A δ) (l : t-δ ≤ s) (k : s < t)
    {z : Point} (h : Kernel.kineticTest Collision.N z.2 ∈ Ioo (11489:ℝ) 16290)
    (p : passed A true t s z) :
    z.1 ∈ A \ U := by
  refine ⟨p.1,fun i => ?_⟩
  have g := b _ i _ p.2
  have j := sub_pos.mpr k
  change 0.184 * δ ≤ dist z.1 (z.1 + (t-s) • speed z.2) at g
  rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg j.le] at g
  linarith only [g,l,mul_lt_mul_of_pos_left (speed_window h).2 j]

theorem late (r : Physical d L hi α K) (src : Charged.SourceAt v.a.p b.P (r.cells s) (Z s))
    (a : MeasurableSet A) (e : ⇑R =ᵐ[volume] screen A q) (j : ∀ p, 0 ≤ q p)
    {P : Cloud} (v : ⇑P =ᵐ[volume] screen (A \ U) q)
    (b : separated U A δ) (l : t-δ ≤ s) (k : s < t) :
    ⟪gate a R true t s,neutron (Z s)⟫ ≤ ⟪P,neutron (Z s)⟫ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial]
  have m := Lp.memLp (neutron (Z s))
  apply integral_mono_ae (m.integrable_mul (Lp.memLp _)) (m.integrable_mul (Lp.memLp _))
  filter_upwards [gate_ae a e true t s,active r src,v] with z f h g
  rw [Pi.mul_apply,Pi.mul_apply,f,g]
  by_cases u : Kernel.kineticTest Collision.N z.2 ∈ Ioo (11489:ℝ) 16290
  · apply mul_le_mul_of_nonneg_left _ h.1
    by_cases w : passed A true t s z
    · rw [screen,ite_eq_left (retained b l k u w),ite_eq_left w]
    rw [ite_eq_right w]
    unfold screen
    split
    · exact j _
    exact le_rfl
  rw [h.2 u,zero_mul,zero_mul]

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
