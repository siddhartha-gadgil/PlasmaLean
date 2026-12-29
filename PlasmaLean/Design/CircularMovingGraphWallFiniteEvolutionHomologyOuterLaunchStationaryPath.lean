/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchTraceJet

/-! # Charts implementing all tangential relabelings -/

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

variable {D W : Set Space} {B V X Y Z : Space → Space} {x : Space} {R Q : ℝ → Space ≃ₜ Space}
    {s t μ p q γ : ℝ} {L K : Matrix}
open scoped ShapeCoefficient


variable {E : Set Space} {Φ χ : Space ≃ₜ Space}

theorem compose_chart (a : Chart W V Φ) (b : Chart W X χ) :
    Chart W (⇑(Φ.trans χ) - id) (Φ.trans χ) := by
  have d : ContDiff ℝ 2 (Φ.trans χ) := b.smooth.comp a.smooth
  have w : ContDiff ℝ 2 (Φ.trans χ).symm := a.backward.comp b.backward
  have g (x) : (fderiv ℝ (Φ.trans χ) x).det = pathJac (⇑(Φ.trans χ) - id) 1 x := by
    rw [pathJac,one_smul,
      fderiv_sub (d.differentiable (by norm_num) x) differentiableAt_id,fderiv_id,
      add_sub_cancel]
  refine ⟨fun x => (add_sub_cancel x (Φ.trans χ x)).symm,d,w,g,?_,?_,?_⟩
  · intro x
    rw [← g,Euler.det_comp (a.smooth.of_le (by norm_num)) (b.smooth.of_le (by norm_num)),
      a.jac,b.jac]
    exact mul_pos (b.pos _) (a.pos _)
  · intro x hx
    change χ (Φ x) = _
    rw [a.fixed hx]
    exact b.fixed hx
  change (χ ∘ Φ) '' W = W
  rw [image_comp,a.keep,b.keep]

def joinPaths (R Q : ℝ → Space ≃ₜ Space) (t : ℝ) := (R t).trans (Q t)

theorem join_velocity (r : Regular R) (q : Regular Q)
    (i : R 0 = Homeomorph.refl _) (j : Q 0 = Homeomorph.refl _) :
    Material.velocity (joinPaths R Q) 0 = Material.velocity Q 0 + Material.velocity R 0 := by
  funext x
  let B := fun p : ℝ × Space => Q p.1 p.2
  have h : HasFDerivAt B (fderiv ℝ B (0,x)) (0,x) :=
    (q.differentiable (by norm_num) _).hasFDerivAt
  have a : fderiv ℝ B (0,x) (1,0) = Material.velocity Q 0 x :=
    (time_direction (Y:=fun s => ⇑(Q s)) q (by norm_num) 0 x).unique (rate_R q 0 x)
  let y := Material.velocity R 0 x
  have b : fderiv ℝ B (0,x) (0,y) = y := by
    have e := h.comp x (hasFDerivAt_prodMk_right (0:ℝ) x)
    have n : B ∘ (fun z => ((0:ℝ),z)) = id := by
      funext z
      simp [B,j]
    rw [n] at e
    have m := e.fderiv
    rw [fderiv_id] at m
    exact congrArg (fun L : Matrix => L y) m.symm
  have w : HasDerivAt (fun t => (t,R t x)) ((1:ℝ),y) 0 :=
    (hasDerivAt_id' _).prodMk (rate_R r 0 x)
  have g : HasFDerivAt B (fderiv ℝ B (0,x)) (0,R 0 x) := by rw [i]; exact h
  have t := g.comp_hasDerivAt 0 w
  rw [show ((1:ℝ),y) = (1,0)+(0,y) by simp,map_add,a,b] at t
  exact t.deriv

structure Sliding (E W : Set Space) (R : ℝ → Space ≃ₜ Space) : Prop where
  reg : Regular R
  base : R 0 = Homeomorph.refl _
  charts : ∀ t, Chart W (displacement R t) (R t)
  face : ∀ᶠ t in 𝓝 (0:ℝ), R t '' frontier E = frontier E

theorem Sliding.join (a : Sliding E W R) (b : Sliding E W Q) :
    Sliding E W (joinPaths R Q) := by
  refine ⟨b.reg.comp (contDiff_fst.prodMk a.reg),?_,
    fun t => compose_chart (a.charts t) (b.charts t),?_⟩
  · rw [joinPaths,a.base,b.base]
    rfl
  filter_upwards [a.face,b.face] with t h e
  change (Q t ∘ R t) '' frontier E = _
  rw [image_comp,h,e]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
