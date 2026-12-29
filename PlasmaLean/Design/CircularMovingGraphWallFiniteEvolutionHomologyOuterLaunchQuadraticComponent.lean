/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticModes

/-! # Cartesian vacuum traction components have C³ launch derivatives -/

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

namespace Quadratic

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ} {T : ℝ → Plane → Space}

variable {z : Plane} {a : ℝ × Space}
variable {P : ℝ → Plane → ℝ}


def componentWeight (Ψ : Space ≃ₜ Space) (o : CurvedFace) (R : ℝ → Space ≃ₜ Space)
    (w : Space) (t : ℝ) (z : Plane) : ℝ :=
  -(movedArea Ψ o z * Material.J R t (movedPoint Ψ o z) *
    ⟪(Material.F R t (movedPoint Ψ o z)).inverse w,movedNormal Ψ o z⟫)

include u

theorem weight_smooth (a : SmoothClock W R) (w : Space) :
    ContDiff ℝ 5 (Function.uncurry (componentWeight Ψ o R w)) := by
  have f : ContDiff ℝ 5 (fun z : ℝ × Space => (Material.F R z.1 z.2).inverse) :=
    contDiff_iff_contDiffAt.mpr fun z =>
      ((invert_chart (a.admissible z.1) z.2).contDiffAt_map_inverse (n:=5)).comp
        z (a.frame.of_le (by norm_num)).contDiffAt
  have h : ContDiff ℝ 5 (fun z : ℝ × Plane => (z.1,movedPoint Ψ o z.2)) :=
    contDiff_fst.prodMk (((u.reg.point_smooth o).of_le (by norm_num)).comp contDiff_snd)
  exact ((((u.reg.area_smooth o).of_le (by norm_num)).comp contDiff_snd).mul
    ((a.det.of_le (by norm_num)).comp h) |>.mul
      (((f.comp h).clm_apply (contDiff_const (c:=w))).inner ℝ
        (((u.reg.normal_smooth o).of_le (by norm_num)).comp contDiff_snd))).neg

theorem component_regular (h : VacuumLaw u R P) (a : SmoothClock W R) (w : Space) :
    let Y := fun t z => componentWeight Ψ o R w t z * P t z
    ContDiff ℝ 3 (firstRate Y) ∧ ContDiff ℝ 3 (secondRate Y) := by
  let Y := fun t z => componentWeight Ψ o R w t z * P t z
  obtain ⟨M,g⟩ := (joint_action u a).component u.reg u.wall.op (moved_inside u) w
  apply Exists.elim (modes_of_orbit (P:=Y) g ?_) (fun _ i => modes_regular i.1 i.2)
  filter_upwards [h.regular] with t b
  obtain ⟨V,k⟩ := a.chart t
  obtain ⟨X,r⟩ := chart_vacuum (outer_side u) k
  refine ⟨((weight_smooth u a w).continuous.comp
    (continuous_const.prodMk continuous_id)).mul b.2.1.1.continuous,periodic_face o ?_,?_⟩
  · intro y z e
    simp only [Y,componentWeight,movedArea_descends Ψ o _ _ e,movedNormal_descends Ψ o _ _ e,
      movedPoint,e,b.2.1.2 _ _ e]
  intro q c p
  have m : Single o (fun z => q z • w) := fun _ _ e => by
    exact congrArg (fun a : ℝ => a • w) (o.descends p.first p.second _ _ e)
  obtain ⟨Z,d,_,l,j⟩ := u.reg.trace o (n:=2) (by norm_num) (c.smul contDiff_const)
    m u.wall.op.isClosed_compl (disjoint_left.mpr (fun _ e i => e (moved_inside u i)))
  have e : EqOn Z 0 Wᶜ := fun _ hx => image_eq_zero_of_notMem_tsupport
    (show _ ∉ tsupport Z from disjoint_left.mp l hx)
  have v := label_work u k ((a.smooth_at t).of_le (by norm_num)) r d e
  rw [show Z ∘ movedPoint Ψ o = _ from funext j,b.2.2.2 _ r _ d e] at v
  refine v.trans (integral_congr_ae ?_)
  filter_upwards with z
  rw [trace,pulledTest,j,Pi.smul_apply',map_smul,real_inner_smul_left]
  dsimp only [Y,signedLoad,componentWeight,Material.F]
  ring

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
