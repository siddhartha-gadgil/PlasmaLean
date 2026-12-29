/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchJointVector
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchTraceJet

/-! # Pure normal representatives at a finite deformation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}


variable {Φ : Space ≃ₜ Space}

theorem SmoothClock.smooth_at (a : SmoothClock W R) (t : ℝ) :
    ContDiff ℝ 14 (R t) :=
  a.reg.comp (contDiff_const.prodMk contDiff_id)

theorem SmoothClock.frame (a : SmoothClock W R) :
    ContDiff ℝ 13 (Function.uncurry (Material.F R)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have s : ContDiffAt ℝ 14 (Function.uncurry (fun z : ℝ × Space => ⇑(R z.1)))
      (z,z.2) := (a.reg.comp (contDiff_fst.fst.prodMk contDiff_snd)).contDiffAt
  exact s.fderiv contDiffAt_snd (by norm_num)

theorem SmoothClock.det (a : SmoothClock W R) :
    ContDiff ℝ 13 (Function.uncurry (Material.J R)) :=
  ContinuousLinearMap.contDiff_det.comp a.frame

def frameNormal (Ψ : Space ≃ₜ Space) (o : CurvedFace) (Φ : Space ≃ₜ Space)
    (h : Plane → ℝ) (z : Plane) := h z • normalVector Ψ o Φ z

include u

theorem frameNormal_test (g : Chart W V Φ) (c : ContDiff ℝ 14 Φ)
    {h : Plane → ℝ} (a : FaceRegular o 2 h) :
    ∃ X, ContDiff ℝ 2 X ∧ EqOn X 0 Wᶜ ∧ X ∘ movedPoint Ψ o = frameNormal Ψ o Φ h ∧
      trace Ψ o (pulledTest Φ X) = h := by
  have s : ContDiff ℝ 2 (frameNormal Ψ o Φ h) :=
    a.1.smul ((vector_rate u.reg o c).of_le (by norm_num))
  have f : Single o (frameNormal Ψ o Φ h) := by
    intro y z e
    rw [frameNormal,frameNormal,a.2 _ _ e,vector_single Ψ o Φ _ _ e]
  obtain ⟨X,d,_,k,l⟩ := u.reg.trace o (n:=2) (by norm_num) s f
    u.wall.op.isClosed_compl (disjoint_left.mpr (fun _ e i => e (moved_inside u i)))
  refine ⟨X,d,fun x hx => ?_,funext l,?_⟩
  · exact image_eq_zero_of_notMem_tsupport (show x ∉ tsupport X from disjoint_left.mp k hx)
  funext y
  rw [trace,pulledTest,l,frameNormal,normalVector,map_smul,
    (invert_chart g _).inverse_apply_self,real_inner_smul_left,real_inner_self_eq_norm_sq,
    u.reg.normal_unit,one_pow,mul_one]

theorem normal_work (g : Chart W V Φ) (c : ContDiff ℝ 14 Φ)
    (m : Gap.Static (W \ core v.S v.w) (H+v.correction.Y) Φ Y)
    (z : ContDiff ℝ 2 Z) (r : EqOn Z 0 Wᶜ)
    {f : Plane → Space}
    (e : ∀ T : Plane → Space, ContDiff ℝ 2 T → Single o T →
      labelWork u Φ T = ∫ z, ⟪f z,T z⟫ ∂cellMeasure) :
    chartWork (W \ core v.S v.w) Φ Y Z =
      ∫ y, ⟪f y,normalVector Ψ o Φ y⟫ * trace Ψ o (pulledTest Φ Z) y ∂cellMeasure := by
  have d : ContDiff ℝ 3 Φ := c.of_le (by norm_num)
  have a : trace Ψ o (pulledTest Φ Z) ∈ speeds Ψ o := ⟨_,pulledTest_regular g d z,rfl⟩
  obtain ⟨X,b,w,h,k⟩ := frameNormal_test u g c ⟨speed_smooth u.reg a,speed_single a⟩
  have t := b.comp ((u.reg.point_smooth o).of_le (by norm_num))
  have s : Single o (X ∘ movedPoint Ψ o) := fun _ _ v => by simp [movedPoint,v]
  rw [work_normal u g d m z r b w k.symm,← label_work u g d m b w,e _ t s,h]
  apply integral_congr_ae
  filter_upwards with y
  rw [frameNormal,real_inner_smul_right,mul_comm]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
