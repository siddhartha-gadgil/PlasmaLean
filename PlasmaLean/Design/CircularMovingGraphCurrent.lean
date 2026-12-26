/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingShapeSymmetryTrace

/-! # Periodic chart currents for the two base traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Fields Forms Construction.Flow Vacuum Real
open Construction.Flow.Persist
open scoped RealInnerProductSpace

/-- A weighted tangential trace in the two angular directions used by
the scalar weak transport equation. -/
def ChartCurrent (i : CurvedFace) (B : Space → Space) (h : AnglePoint → ℝ) : Prop :=
  ∃ u v : AnglePoint → ℝ, ContDiff ℝ 2 u ∧ Periodic u ∧ ContDiff ℝ 2 v ∧ Periodic v ∧
    ∀ q, (i.area q * h q) • B (i.toTestFace.map q) =
      fderiv ℝ i.toTestFace.map q (u q • (1,1) + v q • (0,1))

/-- Injectivity of the tangent map forces every chart lift of a single-valued
trace to respect the periods of the embedding. -/
theorem ChartCurrent.of_chart {i : CurvedFace} {h : AnglePoint → ℝ} {B : Space → Space}
    {A : AnglePoint → AnglePoint} (ca : ContDiff ℝ 2 A)
    (push : ∀ q, fderiv ℝ i.toTestFace.map q (A q) = B (i.toTestFace.map q))
    (ch : ContDiff ℝ 2 h) (ph : Periodic h) : ChartCurrent i B h := by
  let M := fun q => (i.area q * h q) • A q
  have cm : ContDiff ℝ 2 M := (i.area_smooth.mul ch).smul ca
  have per (F : AnglePoint → ℝ) : Periodic (F ∘ M) := by
    have step (d) (e : ∀ q, i.toTestFace.map (q+d) = i.toTestFace.map q)
        (q) (eq : h (q+d) = h q) : M (q+d) = M q := by
      have pa : A (q+d) = A q := by
        apply (show Function.Injective (fderiv ℝ i.toTestFace.map (q+d)) from i.emb.immersion _)
        rw [push,e,← fderiv_comp_add_right,funext e,push]
      simp only [M,CurvedFace.area,pa,eq,jac_per e]
    constructor
    · intro x y
      exact congrArg F (by
        simpa using step (2*π,0) i.emb.periodicTorus.torusMap_add_θ
          (x,y) (by simpa using ph.first x y))
    · intro x y
      exact congrArg F (by
        simpa using step (0,2*π) i.emb.periodicTorus.torusMap_add_φ
          (x,y) (by simpa using ph.second x y))
  refine ⟨fun q => (M q).1,fun q => (M q).2 - (M q).1,cm.fst,per Prod.fst,
    cm.snd.sub cm.fst,per (fun q => q.2-q.1),?_⟩
  intro q
  have e : (M q).1 • ((1,1) : AnglePoint) + ((M q).2 - (M q).1) • (0,1) = M q := by
    ext <;> simp
  rw [e,← push]
  exact (map_smul _ _ _).symm

theorem ChartCurrent.inner_field (i : CurvedFace) {h : AnglePoint → ℝ}
    (ch : ContDiff ℝ 2 h) (ph : Periodic h) : ChartCurrent i i.X h :=
  ChartCurrent.of_chart i.frame.choose_spec.choose_spec.1.contDiff i.components.1 ch ph

theorem ChartCurrent.outer_field (i : CurvedFace) {h : AnglePoint → ℝ}
    (ch : ContDiff ℝ 2 h) (ph : Periodic h) : ChartCurrent i i.Y h :=
  ChartCurrent.of_chart i.frame.choose_spec.choose_spec.2.1.contDiff i.components.2 ch ph

end PlasmaLean.Circular.CoilControl.SmoothBoundary
