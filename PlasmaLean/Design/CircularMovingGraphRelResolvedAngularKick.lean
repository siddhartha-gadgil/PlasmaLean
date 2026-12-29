/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSpin

/-! # The magnetic part of the first phase derivative on one species -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset.Velocity
open Flight.Species Kernel
variable {l : ℝ}

open Average InnerProductSpace
variable {q P Rₘ C : ℝ} {j : Space} {S : Space →ₗ[ℝ] Space}
  {a : Preparation} {c N : ℝ} {z : Zone a c N}
  {f : Flight.Species.Seed (charges q)}

open Angular RelBackground
variable {F : Flight.Species.Phase → ℝ} {G : Flight.Species.Momentum → Space}



def kick (q : ℝ) (B : Space) (p : Flight.Species.Momentum) :=
  charges q p.1 • Fields.cross (V (masses p.1) p.2) B

def mobility (q : ℝ) (e : Space) (p : Flight.Species.Momentum) :=
  charges q p.1 * ⟪e,V (masses p.1) p.2⟫

def turned (F : Flight.Species.Phase → ℝ) (q : ℝ) (x B e : Space) (p : Flight.Species.Momentum) :=
  mobility q e p * derivative F (x,p) (0,kick q B p)

def slice (F : Flight.Species.Phase → ℝ) (x : Space) (i : Fin 6) (p : Space) :=
  F (x,i,p)

theorem slice_diff (a : TestProfile F) (x : Space) (i : Fin 6) (p : Space) :
    HasFDerivAt (slice F x i)
      ((derivative F (x,i,p)).comp (ContinuousLinearMap.inr ℝ Space Space)) p := by
  have d : HasFDerivAt (fun y => (x,y)) (ContinuousLinearMap.inr ℝ Space Space) p :=
    (hasFDerivAt_const (𝕜:=ℝ) x p).prodMk (hasFDerivAt_id p)
  exact ((a.smooth i).differentiable one_ne_zero _).hasFDerivAt.comp p d

theorem slice_cont (a : TestProfile F) (x : Space) (i : Fin 6) :
    ContDiff ℝ 1 (slice F x i) :=
  (a.smooth i).comp (contDiff_const.prodMk contDiff_id)

theorem slice_compact (a : TestProfile F) (x : Space) (i : Fin 6) :
    HasCompactSupport (slice F x i) := by
  apply HasCompactSupport.intro (a.compact.isCompact.image continuous_snd.snd)
  exact fun p h => image_eq_zero_of_notMem_tsupport
    (f:=F) (x:=(x,i,p)) fun k => h ⟨_,k,rfl⟩

theorem kick_eq (q : ℝ) (B p : Space) (i : Fin 6) :
    (0,kick q B (i,p)) =
      (charges q i * (Collision.H (masses i) p)⁻¹) • ((0 : Space),spin B p) := by
  change (0,charges q i • (spin B (V (masses i) p))) = _
  rw [V,map_smul,smul_smul,Prod.smul_mk,smul_zero]

theorem turned_eq (a : TestProfile F) (q : ℝ) (x B e : Space) (i : Fin 6) (p : Space) :
    turned F q x B e (i,p) = charges q i ^ 2 *
      (probe (masses i) e p * fderiv ℝ (slice F x i) p (spin B p)) := by
  have h : (masses i)^2 + ‖p‖^2 = Collision.H (masses i) p ^ 2 :=
    (Real.sq_sqrt (by positivity)).symm
  simp only [turned,mobility,kick_eq,map_smul,smul_eq_mul,V,real_inner_smul_right,
    (slice_diff a x i p).fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply,probe,h]
  ring

end Resolved.Onset.Velocity

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
