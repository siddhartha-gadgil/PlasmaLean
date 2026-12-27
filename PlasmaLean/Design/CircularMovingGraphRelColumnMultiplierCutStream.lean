/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierStream

/-! # Directional derivative of the one-point multiplier -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Multiplier

open Absorption
open Change.Harmonic

variable {T η Z P L : ℝ} {v ψ : ℝ → ℝ} {G : (ℝ × ℝ) × Space → ℝ}

theorem cut_stream (a : Factor T (2*P) L v G) (j : Terminal T ψ)
    (p : 0 < η) (z : 0 < Z) (r : 0 < P) (t : ℝ) (y w : Y) :
    fderiv ℝ (Function.uncurry (cut η Z P ψ G)) (t,y) (1,w) =
      (deriv ψ t * Radial.ringCut Z P (2*η) y +
        ψ t * fderiv ℝ (Radial.ringCut Z P (2*η)) y w) * G ((t,y.1),y.2) +
      ψ t * Radial.ringCut Z P (2*η) y *
        fderiv ℝ G ((t,y.1),y.2) ((1,w.1),w.2) := by
  have c := Radial.annulus z r (show 0 < 2*η by positivity)
  by_cases b : y.2 = 0
  · have u : Radial.ringCut Z P (2*η) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [continuous_snd.norm.continuousAt.eventually
        (gt_mem_nhds (show ‖y.2‖ < 2*η by rw [b,norm_zero]; positivity))] with x hx
      exact c.off x hx
    have d : Function.uncurry (cut η Z P ψ G) =ᶠ[𝓝 (t,y)] fun _ => 0 := by
      filter_upwards [(continuous_snd.tendsto (t,y)).eventually u] with x hx
      simp only [Function.uncurry,cut,hx,mul_zero,zero_mul]
    simp [d.fderiv_eq,u.fderiv_eq,u.eq_of_nhds]
  have g := ((a.smooth (t,y.1) y.2 (norm_pos_iff.mpr b)).differentiableAt (by simp))
  have k := hasFDerivAt_snd (𝕜:=ℝ) (p:=(t,y))
  have l := hasFDerivAt_fst (𝕜:=ℝ) (p:=(t,y))
  have f := (hasFDerivAt_fst (𝕜:=ℝ) (p:=y)).comp (t,y) k
  have h := (hasFDerivAt_snd (𝕜:=ℝ) (p:=y)).comp (t,y) k
  have g' := g.hasFDerivAt.comp (t,y) ((l.prodMk f).prodMk h)
  have d := (j.smooth.differentiable (by simp) t).hasDerivAt.comp_hasFDerivAt (t,y) l
  have u := (c.smooth.differentiable (by simp) y).hasFDerivAt.comp (t,y) k
  erw [((d.mul u).mul g').fderiv]
  simp
  ring

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
