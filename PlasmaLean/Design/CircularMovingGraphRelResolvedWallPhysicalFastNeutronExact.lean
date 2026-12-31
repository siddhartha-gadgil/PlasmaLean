/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronWeak

/-! # Exact all-time neutron evolution in the physical phase density -/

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

theorem compact_inner {Φ : Cloud} (f : ⇑Φ =ᵐ[volume] φ) (Q : Cloud) :
    (∫ z : Point, φ z • Q z) = ⟪Φ,Q⟫ := by
  rw [MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial]
  apply integral_congr_ae
  filter_upwards [f] with z h
  rw [h,smul_eq_mul,mul_comm]

theorem duhamel (r : Physical d L hi α K) (a : α 5 = 0) (p : T ∈ Icc (0:ℝ) 10)
    (i : IntegrableOn Z (Ioc 0 T))
    (src : ∀ s ∈ Icc (0:ℝ) 10, Charged.SourceAt v.a.p b.P (r.cells s) (Z s))
    {X : RelJump.Square} (j : ∀ᵐ z, ∀ᵐ w ∂Species.μ, X (z,w) = r.cells T z w) :
    neutron X = cloud Z T := by
  apply Lp.ext
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num))
    ((Lp.memLp _).locallyIntegrable (by norm_num)) ?_
  intro φ c k
  have m : MemLp φ 2 volume := c.continuous.memLp_of_hasCompactSupport k
  rw [compact_inner m.coeFn_toLp,compact_inner m.coeFn_toLp]
  exact weak r a p i src j (c.of_le (by norm_cast)) k m.coeFn_toLp

theorem cloud_actual (r : Physical d L hi α K) (n : ∀ i, 0 ≤ α i)
    (a : α 5 = 0) (p : T ∈ Icc (0:ℝ) 10) (i : IntegrableOn Z (Ioc 0 T))
    (src : ∀ s ∈ Icc (0:ℝ) 10, Charged.SourceAt v.a.p b.P (r.cells s) (Z s)) :
    ∀ᵐ z, ∀ᵐ w, cloud Z T (z,w) = r.cells T z (5,w) := by
  obtain ⟨U,eu,m⟩ := Charged.population_actual r n p
  let X := m.square.toLp _
  have f : ⇑X =ᵐ[Species.ν] ⇑U := m.square.coeFn_toLp
  have j : ∀ᵐ z, ∀ᵐ w ∂Species.μ, X (z,w) = r.cells T z w := by
    filter_upwards [Measure.ae_ae_of_ae_prod f,eu,
      RelFiber.curry_ae ENNReal.one_ne_top U] with z i e c
    rw [← e]
    filter_upwards [i,c] with w x y
    exact x.trans y.symm
  rw [← duhamel r a p i src j]
  filter_upwards [j,Measure.ae_ae_of_ae_prod (neutron_ae X)] with z h q
  filter_upwards [q,species_ae h (5:Fin 6)] with w x y
  exact x.trans y

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
