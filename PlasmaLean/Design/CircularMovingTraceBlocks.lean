/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTraceVariation

/-! # The three blocks of the pressure derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields MeasureTheory Vacuum Axis Fields.QSRank
open CoilControl SmoothBoundary PhaseData
open scoped RealInnerProductSpace



namespace TraceProduct
variable {X J Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable (F : (X × ℝ) × J → Y) (h : J)

def shapePart := ((fderiv ℝ F (0,h)).comp (ContinuousLinearMap.inl ℝ (X × ℝ) J)).comp
    (ContinuousLinearMap.inl ℝ X ℝ)

def periodPart := ((fderiv ℝ F (0,h)).comp (ContinuousLinearMap.inl ℝ (X × ℝ) J)).comp
    (ContinuousLinearMap.inr ℝ X ℝ)

def incidentPart := (fderiv ℝ F (0,h)).comp (ContinuousLinearMap.inr ℝ (X × ℝ) J)

theorem blocks (c : ContDiffAt ℝ 1 F (0,h)) :
    HasFDerivAt F (((shapePart F h).coprod (periodPart F h)).coprod (incidentPart F h)) (0,h) := by
  have e : ((shapePart F h).coprod (periodPart F h)).coprod (incidentPart F h) =
      fderiv ℝ F (0,h) := by
    apply ContinuousLinearMap.ext
    rintro ⟨⟨x,t⟩,y⟩
    change (fderiv ℝ F (0,h)) ((x,0),0) + (fderiv ℝ F (0,h)) ((0,t),0) +
      (fderiv ℝ F (0,h)) ((0,0),y) = _
    rw [← map_add,← map_add]
    simp
  rw [e]
  exact (c.differentiableAt one_ne_zero).hasFDerivAt

def shapePath (w : X) (s : ℝ) : (X × ℝ) × J := ((s • w,0),h)

theorem direction (c : ContDiffAt ℝ 1 F (0,h)) (w : X) (r : Y →L[ℝ] ℝ) :
    HasDerivAt (fun s => r (F (shapePath h w s))) (r (shapePart F h w)) 0 := by
  have d : HasDerivAt (shapePath h w) ((w,0),0) 0 := by
    unfold shapePath
    simpa [Function.comp_def] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const w).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))).prodMk
        (hasDerivAt_const (0 : ℝ) h)
  have e : shapePath h w 0 = (0,h) := by simp [shapePath]
  have df := (c.differentiableAt one_ne_zero).hasFDerivAt
  have a : HasFDerivAt F (fderiv ℝ F (0,h)) (shapePath h w 0) := by rw [e]; exact df
  exact r.hasFDerivAt.comp_hasDerivAt 0 (a.comp_hasDerivAt 0 d)

end TraceProduct
end PlasmaLean.Circular.Construction.Flow.Persist
