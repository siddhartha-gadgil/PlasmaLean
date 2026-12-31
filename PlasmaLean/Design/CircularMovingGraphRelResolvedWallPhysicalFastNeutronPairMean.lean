/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronPairing

/-! # A physical emission estimate from the antipodal limit -/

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

theorem pair_dominates (r : Physical d L hi α K)
    (src : SourceAt v.a.p b.P (r.cells s) (Z s))
    (a : MeasurableSet A) (e : ⇑R =ᵐ[volume] screen A q)
    (j : ∀ p, q (reverse p) = q p) (q₀ : ∀ p, 0 ≤ q p)
    (d₀ : 0 ≤ D) (b₀ : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D)
    (u : s < t-3.227*D) :
    let G := gate a R true t s
    ⟪R,neutron (Z s)⟫ ≤ ⟪G,neutron (Z s)⟫ + ⟪reflect G,neutron (Z s)⟫ := by
  intro G
  let N := neutron (Z s)
  have m := Lp.memLp N
  rw [← inner_add_left,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial]
  apply integral_mono_ae (m.integrable_mul (Lp.memLp R)) (m.integrable_mul (Lp.memLp _))
  have i := gate_ae a e true t s
  filter_upwards [active r src,Lp.coeFn_add G (reflect G),reflect_ae G,
    (turn_mp reverse).quasiMeasurePreserving.ae i,i,e] with z p o v l g f
  rw [Pi.mul_apply,Pi.mul_apply,o,Pi.add_apply,v,l,g,f]
  by_cases h : Kernel.kineticTest Collision.N z.2 ∈ Ioo (11489:ℝ) 16290
  · apply mul_le_mul_of_nonneg_left _ p.1
    change _ ≤ _ + (if _ then q (reverse z.2) else 0)
    rw [j]
    by_cases y : z.1 ∈ A
    · rw [screen,ite_eq_left y]
      have c := one_passes d₀ b₀ u y h
      rcases c with c|c
      · rw [ite_eq_left c]
        split <;> simp [q₀]
      rw [ite_eq_left c]
      split <;> simp [q₀]
    simp [screen,passed,y,turn]
  change neutron (Z s) z * _ ≤ neutron (Z s) z * _
  rw [p.2 h,zero_mul,zero_mul]

theorem pair_error (r : Physical d L hi α K)
    (src : SourceAt v.a.p b.P (r.cells s) (Z s))
    (a : MeasurableSet A) (e : ⇑R =ᵐ[volume] screen A q)
    (j : ∀ p, q (reverse p) = q p) (q₀ : ∀ p, 0 ≤ q p)
    (d₀ : 0 ≤ D) (b₀ : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D)
    (u : s < t-3.227*D) (y : Isotropic d L hi Y) (g : RadialHistory b Y V)
    (p : s ∈ Ioo (0:ℝ) 10) :
    ⟪R,neutron (Z s)⟫ ≤ 2*⟪gate a R true t s,neutron (Z s)⟫ +
      ‖R‖ * dist (Z s) (V s) := by
  let G := gate a R true t s
  have h : ⟪reflect G - G,neutron (Z s) - neutron (V s)⟫ ≤ ‖R‖*dist (Z s) (V s) := by
    refine (Real.le_norm_self _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [← dist_eq_norm (neutron (Z s)) (neutron (V s))]
    exact mul_le_mul (reflect_gap a e j t s) (neutron_dist _ _) dist_nonneg (norm_nonneg _)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,reflect_inner y g p] at h
  have k := pair_dominates r src a e j q₀ d₀ b₀ u
  dsimp only [G] at h k
  linarith only [h,k]

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
