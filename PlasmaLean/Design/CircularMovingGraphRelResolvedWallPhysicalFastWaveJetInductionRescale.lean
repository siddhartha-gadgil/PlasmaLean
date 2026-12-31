/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionMean

/-! # Normalized time formula for the emerging magnetic field -/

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
open Onset.Relaxation
namespace Moment
open Spectral.Full (decay decay_cont)

variable {a₀ : Preparation} {Z₀ : Zone a₀ c 1} {q R G₀ : ℝ}
    {Ω : Set Space} {Y₀ : Data} (l : SpatialLaunch Z₀ q R G₀ K Ω Y₀)
    {X : Species.Phase → ℝ}

open Spectral.Full (stage decode realTime)

def travel (α : Fin 6 → ℝ) (t s : ℝ) :=
  (t-s) • dipoleCurl l (realTime α s)

theorem travel_cont (α : Fin 6 → ℝ) (t : ℝ) : Continuous (travel l α t) := by
  have j : Continuous (realTime α) :=
    continuous_pi fun _ => ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
  exact (continuous_const.sub continuous_id).smul ((dipoleCurl_cont l).comp j)

theorem induction_scaled (p : 0 < t) (e : ∀ i, 0 ≤ α i) :
    ∫ s in (0:ℝ)..t, travel l α t s = t^2 • induction l (realTime α t) := by
  have k : (fun s => travel l α t (t*s)) =
      fun s => t • lag l (realTime α t) s := by
    funext s
    have a : stage (decode (realTime α t)) s = realTime α (t*s) := by
      funext i
      simp [stage,decode,realTime,ENNReal.toReal_ofReal (mul_nonneg (e i) p.le),mul_assoc]
    rw [travel,lag,a,smul_smul,mul_sub,mul_one]
  have v := intervalIntegral.integral_comp_mul_left (a:=0) (b:=1) (travel l α t) p.ne'
  rw [mul_zero,mul_one,k,intervalIntegral.integral_smul,
    intervalIntegral.integral_of_le zero_le_one] at v
  exact (eq_inv_smul_iff₀ p.ne').mp v |>.symm.trans (by rw [smul_smul,← sq,induction])

theorem taylor_deficit (p : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ t ∈ Ioc (0:ℝ) c, ∀ s ∈ Ioc (0:ℝ) t,
      ‖MaxwellGroup.free (t-s) (Relaxation.deficit l α s) -
        (Relaxation.deficit l α s + travel l α t s)‖ ≤ η*t := by
  obtain ⟨c,h,j⟩ := taylor_response l 0 (half_pos p)
  obtain ⟨k,u,w⟩ := taylor_response l 2 (half_pos p)
  refine ⟨min c k,⟨lt_min h.1 u.1,(min_le_left ..).trans h.2⟩,?_⟩
  intro α m t i s a
  have v : t-s ∈ Icc (0:ℝ) (min c k) :=
    ⟨sub_nonneg.mpr a.2,(sub_le_self _ a.1.le).trans i.2⟩
  have x := j _ (mul_nonneg (m 0) a.1.le) _ (Icc_subset_Icc_right (min_le_left ..) v)
  have y := w _ (mul_nonneg (m 2) a.1.le) _ (Icc_subset_Icc_right (min_le_right ..) v)
  rw [Relaxation.deficit,travel,dipoleCurl,map_add,smul_add,← sub_sub,add_sub_add_comm,
    add_sub_add_comm]
  refine (norm_add_le ..).trans ((add_le_add x y).trans ?_)
  rw [← add_mul,add_halves]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ a.1.le) p.le

end Moment

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
