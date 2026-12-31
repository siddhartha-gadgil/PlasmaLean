/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftLocalDetect
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftSharp
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSkinMarks

/-! # Thermal displacement using only the observed scattering amplitude -/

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
open WallDiffusion

namespace Shift
variable {U D : Set Space} {i : Fin 4} {P E : Measure Book} {δ l A C : ℝ}
    {Q : Fin 4 → Measure Book}

open WallDiffusion.Touch Fast
variable {G V J₀ : Set Space} {s t n R σ : ℝ}

/-- One species, with the scale specified by its own inverse square root.
No conditions on the five other rates enter this estimate. -/
theorem single (b : Family J x (Spatial.chargeUnit ε) M 10) (a : b.Q ≤ L) (k : 0 ≤ K)
    (i : Fin 4) (h : 0 < δ) :
    ∃ s > (0:ℝ), ∀ η > (0:ℝ), ∀ {F w Λ : ℝ} {hi : Rel.Collision.A + 7000 ≤ F}
      {W : Set Space} {S : ℝ → Ray.MatrixField} {d : Loaded b W S w Λ} {α : Fin 6 → ℝ}
      (r : Physical d L hi α K), 1 / η ^ 2 ≤ α i.castSucc.castSucc → ∀ {D : Set Space},
      Cuts.Regular D → ∀ {P : Measure Book}, Process D r.system i P →
        Cohorts P δ 4 (s * η) := by
  have p := Physical.positive_cap b a
  let t := WallDiffusion.expPrice i L δ (capForce ε K i) 4
  let s := 1 + |t|
  have v : 0 < s := by unfold s; positivity
  have z : t ≤ s ^ 2 := by
    unfold s
    nlinarith only [le_abs_self t,abs_nonneg t,sq_nonneg |t|]
  refine ⟨s,v,?_⟩
  intro η u F w Λ hi W S d α r g D o P q y e G t₀
  have f := mul_pos v u
  have m : 1 ≤ 4 * (y / (s * η)) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ ((one_le_div f).mpr e.1))
  refine from_origin o q p (mul_pos (f.trans_le e.1) h) (capForce_nonneg ε k i) m
    ((Charged.price_gaussian i p h (capForce_nonneg ε k i) (by norm_num) f e).trans ?_)
    (r.frequency i) (r.occupied_support o i) (ae_of_all _ (r.force_bound i)) t₀
  refine (div_le_div_of_nonneg_right z (sq_nonneg (s * η))).trans (le_trans ?_ g)
  exact le_of_eq (by field_simp)

theorem coarse {σ : ℝ} (p : 0 < σ) (z : σ ≤ 1) (g : Cohorts P (δ / 2) 4 σ) :
    P.real (excursion δ) ≤ P.real univ * (3 * σ ^ 2) := by
  have m := g 1 ⟨z,le_rfl⟩ univ (fun _ => MeasurableSet.univ)
  rw [Measure.restrict_univ,one_mul,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at m
  refine m.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (by norm_num)) measureReal_nonneg)
  rw [neg_div,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h := Real.add_one_le_exp (4 * (1 / σ) ^ 2 / 2)
  have a := mul_le_mul_of_nonneg_left h (sq_nonneg σ)
  have v : σ ^ 2 * (4 * (1 / σ) ^ 2 / 2) = 2 := by field_simp; ring
  nlinarith only [a,v,sq_nonneg σ]

end Shift

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
