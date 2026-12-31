/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalWidthBudget
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdMeters

/-! # A sufficient SI width for the funded ten-second pulse -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion Fast Fast.Charged

namespace Width
variable {r s t δ l A C : ℝ}

open Spatial

variable {B R : ℝ} {b₀ : Family J x (chargeUnit Gyro.epsVac) M 10}

/-- Work at vacuum permittivity on the installed device. The threshold
on relative radius may depend on the geometry and the jump bound. -/
theorem Range.radii (g : Range b₀ y W S δ) (k : 0 < B)
    (m : ∀ᵐ z ∂sheets v, ‖u.weight z‖ ≤ B) :
    ∃ a ∈ Ioc (0 : ℝ) δ, ∀ r ∈ Ioc (0 : ℝ) a,
    metres J x Gyro.epsVac r (S r) ≤ 0.0193 * B / r ∧
    ∀ R : ℝ, 0.0193 * B ≤ R * r →
      Supported b₀ W S (r * (R / SI.light)) (R / SI.light) := by
  obtain ⟨a,h,c,_⟩ := g.data.2.2.1.meters_sharp v.sharp k m
  refine ⟨a,h,?_⟩
  intro r i
  have p := i.1
  have e := c r i
  constructor
  · rw [metres,← mul_div_assoc]
    exact div_le_div_of_nonneg_right e p.le
  intro R f
  have t := light_pos
  have z : 0 < R := pos_of_mul_pos_left ((by positivity : 0 < 0.0193 * B).trans_le f) p.le
  have q := (g.pulse r (Ioc_subset_Ioc_right h.2 i) (r * (R / SI.light))
    (mul_pos p (div_pos z t))).mp
  rw [mul_div_cancel_left₀ _ p.ne'] at q
  apply q
  apply le_of_mul_le_mul_left _ t
  rw [mul_left_comm SI.light r,mul_div_cancel₀ _ t.ne',mul_comm r]
  exact e.trans f

/-- A sufficient test at the 20 metre reference scale. The test may have
an empty interval if the relative radius limit is too small. -/
theorem Range.twenty (g : Range b₀ y W S δ) (k : 0 < B)
    (m : ∀ᵐ z ∂sheets v, ‖u.weight z‖ ≤ B) :
    ∃ a ∈ Ioc (0 : ℝ) δ, ∀ r ∈ Icc (0.000965 * B) a,
      Supported b₀ W S (r * (20 / SI.light)) (20 / SI.light) := by
  obtain ⟨a,p,h⟩ := g.radii k m
  refine ⟨a,p,?_⟩
  intro r i
  exact (h r ⟨(by positivity : 0 < 0.000965 * B).trans_le i.1,i.2⟩).2 20
    (by linarith only [i.1])

/-- A single bound on the jump works for all sufficiently narrow collars.
Each resulting interval contains funded launches at every sufficiently
large length multiplier, with a displayed sufficient size. -/
theorem bounded_radii (J : Gaps u) (x : Zone v.a c 1) (y : Zone v.a c 0.9) :
    ∃ B > (0 : ℝ), (∀ᵐ z ∂sheets v, ‖u.weight z‖ ≤ B) ∧
    ∃ ρ > (0 : ℝ), ∀ s ∈ Ioc (0 : ℝ) ρ, ∃ M, ∃ S : ℝ → Ray.MatrixField,
    ∃ b : Family J x (chargeUnit Gyro.epsVac) M 10, ∃ δ a : ℝ,
      Range b y (thickening s (faces v)) S δ ∧ a ∈ Ioc (0 : ℝ) δ ∧
      ∀ r ∈ Ioc (0 : ℝ) a, ∀ R ≥ 0.0193 * B / r,
        Supported b (thickening s (faces v)) S (r * (R / SI.light)) (R / SI.light) := by
  obtain ⟨B,p,k⟩ := u.bounded
  obtain ⟨ρ,j,q⟩ := funded J x y
  refine ⟨B,p,k,ρ,j,?_⟩
  intro s i
  obtain ⟨M,S,h⟩ := q s i
  obtain ⟨b,δ,g⟩ := h Gyro.epsVac (by norm_num [Gyro.epsVac])
  obtain ⟨a,w,t⟩ := g.radii p k
  exact ⟨M,S,b,δ,a,g,w,fun r n R l => (t r n).2 R ((div_le_iff₀ n.1).mp l)⟩

open Onset.Sensor

/-- The same positive interval carries both bounds on the minimum
physical length. In particular the length grows as the reciprocal
of relative width along every such small-radius family. -/
theorem Range.interval (g : Range b₀ y W S δ) (h : 0 ≤ M) (p : Plane) (k : 0 < B)
    (m : ∀ᵐ z ∂sheets v, ‖u.weight z‖ ≤ B) :
    ∃ a ∈ Ioc (0 : ℝ) δ, ∀ r ∈ Ioc (0 : ℝ) a,
      metres J x Gyro.epsVac r (S r) ∈ Ioc (jumpSI v p / r) (0.0193 * B / r) := by
  obtain ⟨a,i,u⟩ := g.radii k m
  obtain ⟨b,t,j⟩ := jump_loaded J h p
  refine ⟨min a b,⟨lt_min i.1 t,(min_le_left ..).trans i.2⟩,?_⟩
  intro r z
  have w : r ∈ Ioc (0 : ℝ) a := ⟨z.1,(le_min_iff.mp z.2).1⟩
  obtain ⟨pw,⟨d,_⟩,_⟩ := g.endpoint (Ioc_subset_Ioc_right i.2 w)
  have eq : threshold J x (chargeUnit Gyro.epsVac) r (S r) /
      (threshold J x (chargeUnit Gyro.epsVac) r (S r) / r) = r := by
    have := pw.1
    have := w.1
    field_simp
  refine ⟨?_,(u r w).1⟩
  rw [metres,← mul_div_assoc]
  exact div_lt_div_of_pos_right (j (eq.le.trans (le_min_iff.mp z.2).2) d) w.1

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
