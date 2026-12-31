/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveDuhamel

/-! # Spatial SI scaling and real field readings in L² -/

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


variable {A : MaxwellGroup.State} {q : ℝ} {f : Space → Space}
  {P : MaxwellGroup.Fiber →L[ℝ] Space}

def scale (q : ℝ) (P : MaxwellGroup.Fiber →L[ℝ] Space) :=
  (‖q‖*‖P‖)^2 * SI.light^3

theorem scale_nonneg (q : ℝ) (P : MaxwellGroup.Fiber →L[ℝ] Space) : 0 ≤ scale q P :=
  mul_nonneg (sq_nonneg _) (pow_nonneg light_pos.le _)

theorem scale_read (h : ∀ᵐ a ∂volume, f a = q • P (A (Spatial.back a))) :
    MemLp f 2 volume ∧ (∫ a, ‖f a‖^2) ≤ scale q P * ‖A‖^2 := by
  have k : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
  have i : Integrable (fun a => ‖A a‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable A)).mp (Lp.memLp _)
  have j : Integrable (fun a => ‖A (Spatial.back a)‖^2) :=
    i.comp_smul (inv_ne_zero light_pos.ne')
  have n : AEStronglyMeasurable f volume :=
    (((P.comp_memLp A).aestronglyMeasurable.comp_quasiMeasurePreserving k).const_smul q).congr (h.mono fun _ x => x.symm)
  have u : ∀ᵐ a ∂volume, ‖f a‖^2 ≤ (‖q‖*‖P‖)^2 * ‖A (Spatial.back a)‖^2 := by
    filter_upwards [h] with a v
    rw [← mul_pow,v,norm_smul,mul_assoc]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (P.le_opNorm _) (norm_nonneg _)) 2
  have l := j.const_mul ((‖q‖*‖P‖)^2)
  have m : Integrable (fun a => ‖f a‖^2) := by
    apply l.mono' (n.norm.pow 2)
    filter_upwards [u] with a v
    exact (Real.norm_of_nonneg (sq_nonneg _)).trans_le v
  refine ⟨(memLp_two_iff_integrable_sq_norm n).mpr m,(integral_mono_ae m l u).trans_eq ?_⟩
  have w := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Space)
    (fun a => ‖A a‖^2) light_pos.le
  rw [show Module.finrank ℝ Space = 3 from finrank_euclideanSpace_fin,smul_eq_mul] at w
  rw [integral_const_mul,scale,mul_assoc,← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  exact congrArg ((‖q‖*‖P‖)^2 * ·) w

def freeState (d : Loaded b W S w Λ) (t : ℝ) :=
  MaxwellGroup.free t (field v d.width d.length)

def electric (d : Loaded b W S w Λ) (t : ℝ) (x : Space) :=
  electricUnit ε • readE (freeState d t (Spatial.back x))

/-- Dynamic part of the magnetic field in SI units. -/
def magnetic (d : Loaded b W S w Λ) (t : ℝ) (x : Space) :=
  magneticUnit ε • readB (freeState d t (Spatial.back x))

def background (_d : Loaded b W S w Λ) (x : Space) :=
  magneticUnit ε • v.H (Dilation.back (SI.light*Λ) x)

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
