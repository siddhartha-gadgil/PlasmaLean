/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchTripleWitness

/-! # Arbitrary directions admit simultaneous supporting labels at a common velocity -/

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

namespace Triple

open Envelope

variable {D : Set Space} {P : Space ≃ₜ Space} {Q : ℝ → Space ≃ₜ Space}
    {x y : Space} {v : Labels} {z : Probe} {t : ℝ}



def Supports (D : Set Space) (n x : Space) :=
  x ∈ D ∧ ∀ y ∈ D, ⟪n,y⟫ ≤ ⟪n,x⟫

theorem supports (k : IsCompact D) (j : D.Nonempty) (n : Space) :
    ∃ x, Supports D n x := by
  obtain ⟨x,hx,h⟩ := k.exists_isMaxOn j (innerSL ℝ n).continuous.continuousOn
  exact ⟨x,hx,fun _ hy => h hy⟩

theorem polar_estimate {w n u : Space} (k : IsCompact D) (hx : x ∈ D) (hw : w ∈ D)
    (e : ‖u-w-(-t • n)‖^2 ≤ ‖x-w-(-t • n)‖^2) :
    2*t*(⟪n,u⟫ - ⟪n,x⟫) ≤ Metric.diam D ^ 2 := by
  have p := Metric.dist_le_diam_of_mem k.isBounded hx hw
  rw [dist_eq_norm] at p
  rw [neg_smul,sub_neg_eq_add,sub_neg_eq_add,norm_add_sq_real,norm_add_sq_real,
    real_inner_smul_right,real_inner_smul_right,
    real_inner_comm n (u-w),real_inner_comm n (x-w),
    inner_sub_right,inner_sub_right] at e
  linarith only [e,sq_nonneg ‖u-w‖,pow_le_pow_left₀ (norm_nonneg _) p 2]

theorem Rigid.pair (b : Rigid D Q) (e : Q 0 = Homeomorph.refl _)
    (k : IsCompact D) (j : D.Nonempty) (c : Regular Q)
    (a : EqOn (acceleration Q 0) 0 D) (n m : Space) :
    ∃ x y, Supports D n x ∧ Supports D m y ∧
      Material.velocity Q 0 x = Material.velocity Q 0 y := by
  let V := Material.velocity Q 0
  let K := (D ×ˢ D) ∩ {z : Space × Space | V z.1 = V z.2}
  have d : Continuous V := (smooth_velocity c).continuous.comp
    (continuous_const.prodMk continuous_id)
  have cp : IsCompact K := (k.prod k).inter_right
    (isClosed_eq (d.comp continuous_fst) (d.comp continuous_snd))
  obtain ⟨x,hx⟩ := j
  have ne : K.Nonempty := ⟨(x,x),⟨hx,hx⟩,rfl⟩
  have g : Continuous (fun z : Space × Space => ⟪n,z.1⟫ + ⟪m,z.2⟫) :=
    (continuous_const.inner continuous_fst).add (continuous_const.inner continuous_snd)
  obtain ⟨⟨u,v⟩,⟨⟨hu,hv⟩,w⟩,s⟩ := cp.exists_isMaxOn ne g.continuousOn
  have r (x y : Space) (px : x ∈ D) (py : y ∈ D) :
      ⟪n,x⟫ + ⟪m,y⟫ ≤ ⟪n,u⟫ + ⟪m,v⟫ := by
    by_contra! i
    let δ := (⟪n,x⟫ + ⟪m,y⟫) - (⟪n,u⟫ + ⟪m,v⟫)
    have p : 0 < δ := sub_pos.mpr i
    let t := (Metric.diam D ^ 2 + 1) / δ
    have h : t * δ = Metric.diam D ^ 2 + 1 := div_mul_cancel₀ _ p.ne'
    have l : 0 < t := div_pos (by positivity) p
    obtain ⟨x',hx',y',hy',w',hw',j',_,r₁,r₂⟩ := b.maximal e k ⟨x,px⟩ c a (-t • n,-t • m)
    have g₁ := polar_estimate (u:=x) (t:=t) (n:=n) k hx' hw' (r₁ x px)
    have g₂ := polar_estimate (u:=y) (t:=t) (n:=m) k hy' hw' (r₂ y py)
    have g₃ : ⟪n,x'⟫ + ⟪m,y'⟫ ≤ ⟪n,u⟫ + ⟪m,v⟫ := s (show (x',y') ∈ K from ⟨⟨hx',hy'⟩,j'⟩)
    unfold δ at h
    linarith only [h,g₁,g₂,mul_le_mul_of_nonneg_left g₃ l.le]
  exact ⟨u,v,⟨hu,fun y hy => (add_le_add_iff_right _).mp (r y v hy hv)⟩,
    ⟨hv,fun y hy => (add_le_add_iff_left _).mp (r u y hu hy)⟩,w⟩

end Triple

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
