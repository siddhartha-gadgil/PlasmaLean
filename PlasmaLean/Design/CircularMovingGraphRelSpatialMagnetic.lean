/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialWinding

/-! # The minimum vacuum response and ideal terms in physical units -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial Stress Forms GraphMetric.Dilation Vacuum Newton Frequency WallVacuum
open CoilControl.SmoothBoundary Fields.QSRank CurvedFace
open scoped RealInnerProductSpace
namespace Amplitude

variable {d L : ℝ} {X Y : Space → Space} {S N : Map3} {g : Label} {D : Set Space}

theorem face (S : Map3) (X : Space → Space) (g : Label) (a : Space → Space) (d : ℝ) :
    facePair S (d • X) g a = d * facePair S X g a := by
  unfold facePair
  rw [← integral_const_mul]
  congr 1
  funext x
  rw [Pi.smul_apply,smul_comm _ d,real_inner_smul_left,mul_left_comm]

theorem solves (s : WallVacuum.Solves D (fun a => -facePair S X g a) Y) (d : ℝ) :
    WallVacuum.Solves D (fun a => -facePair S (d • X) g a) (d • Y) := by
  refine ⟨s.1.const_smul d,fun a c => ?_⟩
  simp only [Pi.smul_apply,real_inner_smul_left,integral_const_mul,s.2 a c,face,mul_neg]

theorem least {T : ShellL2 D} (s : Least D (fun a => -facePair S X g a) T) (hd : 0 < d) :
    Least D (fun a => -facePair S (d • X) g a) (d • T : ShellL2 D) := by
  have e : ⇑(d • T : ShellL2 D) =ᵐ[volume.restrict D] d • ⇑T := Lp.coeFn_smul _ _
  refine ⟨⟨Lp.memLp _,fun a c => Eq.trans (integral_congr_ae ?_) ((solves s.1 d).2 a c)⟩,?_⟩
  · exact e.mono fun x hx => by dsimp only; rw [hx]
  intro Z z
  have inv := solves z d⁻¹
  rw [inv_smul_smul₀ hd.ne'] at inv
  rw [energy_ae e,Load.energy_smul]
  apply le_trans (mul_le_mul_of_nonneg_left (s.2 _ inv) (sq_nonneg d))
  rw [Load.energy_smul,← mul_assoc,inv_pow,mul_inv_cancel₀ (by positivity),one_mul]

theorem curl (X Y : Space → Space) (d : ℝ) : frozen X (d • Y) = d • frozen X Y := by
  have a : (fun x => cross (X x) ((d • Y) x)) = d • (fun x => cross (X x) (Y x)) := by
    funext x
    change crossBilinear _ (d • Y x) = _
    rw [map_smul]
    rfl
  funext x
  rw [frozen,fieldCurl,a,fderiv_const_smul_field,Pi.smul_apply,Fields.CylAlgebra.curlOp_smul]
  rfl

theorem jump (S N : Map3) (X Y : Space → Space) (g : Label) (d : ℝ) :
    Load.potential (normalJump S N (d • X) (d • Y)) g =
      d^2 * Load.potential (normalJump S N X Y) g := by
  have p : pressureDifference (d • X) (d • Y) = d^2 • pressureDifference X Y := by
    funext x
    simp only [pressureDifference,Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,smul_eq_mul]
    ring
  unfold Load.potential
  rw [← integral_const_mul]
  congr 1
  funext x
  simp only [normalJump,p,fderiv_const_smul_field,Pi.smul_apply]
  change faceJac S x * (d^2 * fderiv ℝ (pressureDifference X Y) (S x) (N x)) * g x ^ 2 = _
  ring

end Amplitude

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
