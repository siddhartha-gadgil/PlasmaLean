/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchInverse

/-! # Initial stresses on an arbitrary moving plasma sheet -/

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

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


variable {Q : ℝ → Space ≃ₜ Space}

def readout (B : Space → Space) (Q R : ℝ → Space ≃ₜ Space) (p γ t : ℝ) (x : Space) :=
  pressure B Q p γ t (R t x)

def loadMap (B : Space → Space) (Q R : ℝ → Space ≃ₜ Space)
    (p γ t : ℝ) (x : Space) : Matrix :=
  (Material.J R t x * (p - readout B Q R p γ t x)) • (Material.F R t x).inverse

theorem zero_label (l : Q 0 = Homeomorph.refl _) (z : R 0 = Homeomorph.refl _) (x : Space) :
    label Q R 0 x = x := by simp [label,l,z]

theorem readout_pull (h : 0 < Material.J Q t (label Q R t x)) (B : Space → Space)
    (p γ : ℝ) :
    readout B Q R p γ t x =
      ‖(Material.J Q t (label Q R t x))⁻¹ •
        Material.F Q t (label Q R t x) (B (label Q R t x))‖^2 / 2 +
          p * ((Material.J Q t (label Q R t x))⁻¹)^γ := by
  have e : Q t (label Q R t x) = R t x := (Q t).apply_symm_apply _
  rw [← pull_pressure h B p γ,e]
  rfl

theorem first_readout (l : Q 0 = Homeomorph.refl _) (z : R 0 = Homeomorph.refl _) (B : Space → Space)
    (p γ : ℝ) (x : Space) : readout B Q R p γ 0 x = ‖B x‖^2 / 2 + p := by
  have h : 0 < Material.J Q 0 (label Q R 0 x) := by rw [first_J l]; exact zero_lt_one
  rw [readout_pull h,first_J l,first_F l,zero_label l z]
  simp

theorem first_load (l : Q 0 = Homeomorph.refl _) (z : R 0 = Homeomorph.refl _) (B : Space → Space)
    (p γ : ℝ) (x : Space) :
    loadMap B Q R p γ 0 x = -(‖B x‖^2 / 2) • ContinuousLinearMap.id ℝ Space := by
  rw [loadMap,first_J z,first_F z,first_readout l z]
  simp

theorem readout_smooth (a : Regular Q) (c : Regular R) (l : Q 0 = Homeomorph.refl _)
    (z : R 0 = Homeomorph.refl _) (k : ContDiffAt ℝ 1 B x) (p γ : ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry (readout B Q R p γ)) (0,x) := by
  have r : ContDiffAt ℝ 1 (fun y : ℝ × Space => (y.1,label Q R y.1 y.2)) (0,x) := by
    have e : (0,R 0 x) = ((0:ℝ),x) := by simp [z]
    have b := first_inverse a l x
    rw [← e] at b
    exact (contDiffAt_fst.prodMk (b.comp (0,x) (contDiff_fst.prodMk c).contDiffAt)).of_le
      (show (1:ℕ∞ω) ≤ 2 by norm_num)
  have f := (smooth_F a).contDiffAt.comp (0,x) r
  have j := (smooth_J a).contDiffAt.comp (0,x) r
  have b : ContDiffAt ℝ 1 B (label Q R 0 x) := by rwa [zero_label l z]
  have h : 0 < Material.J Q 0 (label Q R 0 x) := by rw [first_J l]; exact zero_lt_one
  have i := j.inv h.ne'
  have g := ((i.smul (f.clm_apply (b.comp (0,x) r.snd))).norm_sq ℝ).div_const (2:ℝ)
  have q := (contDiffAt_const (c:=p)).mul
    (i.rpow_const_of_ne (p:=γ) (inv_ne_zero h.ne'))
  apply (g.add q).congr_of_eventuallyEq
  filter_upwards [j.continuousAt.eventually (lt_mem_nhds h)] with y hy
  exact readout_pull hy B p γ

theorem load_smooth (a : Regular Q) (c : Regular R) (l : Q 0 = Homeomorph.refl _)
    (z : R 0 = Homeomorph.refl _) (k : ContDiffAt ℝ 1 B x) (p γ : ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry (loadMap B Q R p γ)) (0,x) := by
  have h : 0 < Material.J R 0 x := by rw [first_J z]; exact zero_lt_one
  have i := invertible h
  have r := (i.contDiffAt_map_inverse (n:=1)).comp (0,x) (smooth_F c).contDiffAt
  exact ((smooth_J c).contDiffAt.mul (contDiffAt_const.sub
    (readout_smooth a c l z k p γ))).smul r

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
