/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphEnergyLawCross

/-! # Quadratic magnetic energy for local vacuum fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Fields.CylAlgebra Load

variable {V W B : Space → Space} {D K Ω : Set Space}

theorem frozen_add (cv : ContDiff ℝ 1 V) (cw : ContDiff ℝ 1 W) (cb : ContDiff ℝ 1 B) :
    frozen (V+W) B = frozen V B + frozen W B := by
  have d {Y : Space → Space} (cy : ContDiff ℝ 1 Y) :
      Differentiable ℝ (fun x => cross (Y x) (B x)) :=
    ((crossBilinear.contDiff.comp cy).clm_apply cb).differentiable one_ne_zero
  have eq : (fun x => cross ((V+W) x) (B x)) =
      (fun x => cross (V x) (B x)) + (fun x => cross (W x) (B x)) := by
    funext x
    change crossBilinear (V x + W x) (B x) = _
    rw [map_add]
    rfl
  funext x
  rw [frozen,fieldCurl,eq,fderiv_add (d cv x) (d cw x),curlOp_add]
  rfl

theorem frozen_smul (a : ℝ) (cv : ContDiff ℝ 1 V) (cb : ContDiff ℝ 1 B) :
    frozen (a • V) B = a • frozen V B := by
  have d : Differentiable ℝ (fun x => cross (V x) (B x)) :=
    ((crossBilinear.contDiff.comp cv).clm_apply cb).differentiable one_ne_zero
  have eq : (fun x => cross ((a • V) x) (B x)) =
      a • (fun x => cross (V x) (B x)) := by
    funext x
    change crossBilinear (a • V x) (B x) = _
    rw [map_smul]
    rfl
  funext x
  rw [frozen,fieldCurl,eq,fderiv_const_smul (d x),curlOp_smul]
  rfl

private theorem frozen_finite (cp : IsCompact K) (sub : D ⊆ K) (cv : ContDiff ℝ 1 V)
    (cb : ContDiff ℝ 1 B) : MemLp (frozen V B) 2 (volume.restrict D) := by
  have ca : ContDiff ℝ 1 (fun y => cross (V y) (B y)) :=
    (crossBilinear.contDiff.comp cv).clm_apply cb
  have c : Continuous (frozen V B) := by
    have da := ca.continuous_fderiv one_ne_zero
    unfold frozen fieldCurl curlOp
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).mpr
  exact ((c.norm.pow 2).continuousOn.integrableOn_compact cp).mono_set sub

theorem frozen_energy_cross (a : ℝ) (cv : ContDiff ℝ 1 V) (cw : ContDiff ℝ 1 W)
    (cp : IsCompact K) (md : MeasurableSet D) (sub : D ⊆ K)
    (op : IsOpen Ω) (inc : K ⊆ Ω) (cb : ContDiffOn ℝ 1 B Ω) :
    Load.energy D (frozen (a • V+W) B) = a^2*Load.energy D (frozen V B) + Load.energy D (frozen W B) +
      a*(Load.energy D (frozen (V+W) B) - Load.energy D (frozen V B) - Load.energy D (frozen W B)) := by
  obtain ⟨F,cf,_,_,e⟩ := frozen_extension cp op inc (by norm_num) cb
  have id (Y) : Load.energy D (frozen Y B) = Load.energy D (frozen Y F) :=
    setIntegral_congr_fun md (fun x hx => congrArg (fun w => ‖w‖^2) (e Y (sub hx)).symm)
  simp only [id]
  rw [frozen_add (V := a • V) (contDiff_const.smul cv) cw cf, frozen_smul a cv cf,
    frozen_add cv cw cf]
  exact energy_cross a (frozen_finite cp sub cv cf) (frozen_finite cp sub cw cf)

theorem frozen_energy_smul (a : ℝ) (cv : ContDiff ℝ 1 V)
    (cp : IsCompact K) (md : MeasurableSet D) (sub : D ⊆ K)
    (op : IsOpen Ω) (inc : K ⊆ Ω) (cb : ContDiffOn ℝ 1 B Ω) :
    Load.energy D (frozen (a • V) B) = a^2*Load.energy D (frozen V B) := by
  obtain ⟨F,cf,_,_,e⟩ := frozen_extension cp op inc (by norm_num) cb
  have id (Y) : Load.energy D (frozen Y B) = Load.energy D (frozen Y F) :=
    setIntegral_congr_fun md (fun x hx => congrArg (fun w => ‖w‖^2) (e Y (sub hx)).symm)
  rw [id,id V,frozen_smul a cv cf,energy_smul]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
