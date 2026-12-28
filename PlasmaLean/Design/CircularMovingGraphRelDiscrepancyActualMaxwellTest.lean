/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellSlices

/-! # Smooth spacetime tests as moving vectors in the Maxwell graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open MaxwellGroup MaxwellGroup.Kirchhoff
open Sample Transport
open scoped RealInnerProductSpace ContDiff ENNReal

variable {b : ℝ × Space → MaxwellGroup.Fiber}

def dt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × Space → E) (p : ℝ × Space) := fderiv ℝ f p (1,0)

def rot (b : ℝ × Space → MaxwellGroup.Fiber) (p : ℝ × Space) :=
  curlFull (fun x => b (p.1,x)) p.2

theorem space_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × Space → E} (c : ContDiff ℝ 1 f) (s : ℝ) (x y : Space) :
    fderiv ℝ (fun z => f (s,z)) x y = fderiv ℝ f (s,x) (0,y) := by
  have h := (c.differentiable one_ne_zero (s,x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) s x)
  exact congrArg (fun u : Space →L[ℝ] E => u y) h.fderiv

theorem time_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × Space → E} (c : ContDiff ℝ 1 f) (s : ℝ) (x : Space) :
    HasDerivAt (fun t => f (t,x)) (dt f (s,x)) s :=
  (c.differentiable one_ne_zero (s,x)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))

private theorem part_reg (c : ContDiff ℝ 1 b) (k : HasCompactSupport b) (i : Fin 3) :
    Continuous (fun p : ℝ × Space => curlPart i (fun x => b (p.1,x)) p.2) ∧
    HasCompactSupport (fun p : ℝ × Space => curlPart i (fun x => b (p.1,x)) p.2) := by
  simp only [curlPart,space_deriv c]
  let m := (blockL (coord i)).toContinuousLinearMap
  exact ⟨m.continuous.comp ((c.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := ((0:ℝ),coord i)))),
    (k.fderiv ℝ).comp_left (g := fun u : (ℝ × Space) →L[ℝ] MaxwellGroup.Fiber =>
      m (u (0,coord i))) (m.map_zero)⟩

theorem moving (c : ContDiff ℝ 1 b) (k : HasCompactSupport b) :
    ∃ v d w, Moving v d w ∧ Realizes v b ∧ Realizes d (dt b) ∧ Realizes w (rot b) := by
  have h := part_reg c k
  have cr : Continuous (rot b) := (((h 0).1.add (h 1).1).add (h 2).1)
  have kr : HasCompactSupport (rot b) := (((h 0).2.add (h 1).2).add (h 2).2)
  have cd : Continuous (dt b) :=
    (c.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := ((1:ℝ),(0:Space))))
  have kd : HasCompactSupport (dt b) :=
    (k.fderiv ℝ).comp_left (g := fun u : (ℝ × Space) →L[ℝ] MaxwellGroup.Fiber =>
      u (1,0)) rfl
  obtain ⟨v,a⟩ := realize c.continuous k
  obtain ⟨d,f⟩ := realize cd kd
  obtain ⟨w,j⟩ := realize cr kr
  refine ⟨v,d,w,⟨a.derivative f cd kd (time_deriv c),?_,f.cont cd kd,j.cont cr kr⟩,a,f,j⟩
  intro t
  have ct : ContDiff ℝ 1 (fun x => b (t,x)) := c.comp (contDiff_const.prodMk contDiff_id)
  exact classical_graph ct (slices k t) (a t) (j t)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
