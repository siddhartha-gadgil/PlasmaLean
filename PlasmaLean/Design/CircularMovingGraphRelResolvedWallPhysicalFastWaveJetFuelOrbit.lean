/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetOmitted
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailDecay

/-! # The pure tritium quadrupole at a fixed physical launch -/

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

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Exposure
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

def orbit (_d : Loaded b W S w Λ) (s : ℝ) : Species.Phase → ℝ :=
  angular x (chargeUnit ε) (J.state w Λ (S (w/Λ)))
    (fun i r => primary 1 i/r^3) s

def resting (_d : Loaded b W S w Λ) (z : Species.Phase) :=
  if z.2.1 = 1 then
    piece x (chargeUnit ε) (J.state w Λ (S (w/Λ))) .scalar 1 z.1 z.2.2
  else launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) z

variable (d : Loaded b W S w Λ)

theorem orbit_zero :
    orbit d 0 = launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) :=
  angular_zero _ _ _ _

theorem orbit_eq (s : ℝ) (z : Species.Phase) :
    orbit d s z = resting d z + Real.exp (-(6/‖z.2.2‖^3)*s) *
      (orbit d 0 z - resting d z) := by
  rcases z with ⟨x₀,i,p⟩
  by_cases h : i = 1
  · subst i
    simp only [orbit,resting,ite_true,angular_formula,
      dipole_rest _ _ _ _ _ (by norm_num : (1:Fin 6) ≠ 0) (by norm_num),
      primary,one_div,mul_zero,Real.exp_zero]
    rw [div_eq_mul_inv]
    ring
  have e : orbit d s (x₀,i,p) = orbit d 0 (x₀,i,p) := by
    simp [orbit,angular_formula,primary,h]
  rw [e,orbit_zero,resting,ite_eq_right (show (x₀,i,p).2.1 ≠ 1 from h),sub_self,mul_zero,add_zero]

theorem orbit_mem (p : ℝ≥0∞) (h : 0 ≤ s) :
    MemLp (orbit d s) p Species.ν :=
  angular_memLp d.profile.data (fun _ => by fun_prop)
    (fun i _ j => div_nonneg (primary_nonneg i) (by positivity)) p h

theorem orbit_test (h : 0 ≤ s) : TestProfile (orbit d s) := by
  rcases h.eq_or_lt with e|e
  · rw [← e,orbit_zero]
    exact launch_test d.profile.data
  exact angular_test d.profile.data primary_nonneg e

theorem resting_test : TestProfile (resting d) := by
  constructor
  · intro i
    change ContDiff ℝ 1 (fun y : Space × Space => resting d (y.1,i,y.2))
    by_cases q : i = 1
    · subst i
      simp only [resting,ite_true]
      exact (piece_smooth d.profile.data .scalar 1).of_le (by simp)
    simp only [resting,ite_eq_right q]
    exact (launch_test d.profile.data).smooth i
  obtain ⟨A,_,h⟩ := piece_ball d.profile.data
  refine HasCompactSupport.intro (cylinder_compact A b.Rₘ) ?_
  rintro ⟨z,i,p⟩ m
  have y (k : Mode) : piece x (chargeUnit ε) (J.state w Λ (S (w/Λ))) k i z p = 0 := by
    by_contra e
    exact m ⟨mem_closedBall_zero_iff.mpr (h k i z p e).1,trivial,
      mem_closedBall_zero_iff.mpr (h k i z p e).2⟩
  by_cases w' : i = 1
  · subst i
    exact y .scalar
  rw [resting,ite_eq_right (show (z,i,p).2.1 ≠ 1 from w'),← orbit_zero d,orbit,angular_formula]
  simp [y]

theorem resting_mem (p : ℝ≥0∞) : MemLp (resting d) p Species.ν :=
  (resting_test d).continuous.memLp_of_hasCompactSupport (resting_test d).compact
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
