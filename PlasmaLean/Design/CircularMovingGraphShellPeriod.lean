/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingControlPressure
public import PlasmaLean.Design.CircularMovingSpectralTrace

/-! # Period and incident variations of the scaled shell trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields Frequency TraceProduct

variable {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    (i : CurvedFace) (a b : SurfacePair → VectorModes) (h : J) (c : ℝ)

omit [NormedAddCommGroup J] [NormedSpace ℝ J] in
/-- The shell scale varies linearly along the period direction. -/
theorem shell_period (base : (spectralTrace (s := 18) (by norm_num)).Reference i a b 0) :
    i.FieldChange (spectralTrace (s := 18) (by norm_num))
      (fun p : (SurfacePair × ℝ) × J => a p.1.1)
      (fun p => (1 + p.1.2 * c) • b p.1.1) (periodPath SurfacePair h) (c • i.Y) := by
  constructor
  · intro z
    exact hasDerivAt_const (0:ℝ) (vectorEval (s := 18) (by norm_num) z (a 0))
  intro z
  let t := spectralTrace (s := 18) (by norm_num)
  change HasDerivAt (fun s : ℝ => t.field z ((1 + s*c) • b 0))
    (c • i.Y (i.toTestFace.map z)) 0
  simp_rw [map_smul,show t.field z (b 0) = _ from (base z).2]
  simpa only [one_mul] using
    ((((hasDerivAt_id' (0:ℝ)).mul_const c).const_add 1).smul_const (i.Y (i.toTestFace.map z)))

/-- Neither trace depends on the incident parameter at fixed shape and period. -/
theorem shell_incident (w : J) :
    i.FieldChange (spectralTrace (s := 18) (by norm_num))
      (fun p : (SurfacePair × ℝ) × J => a p.1.1)
      (fun p => (1 + p.1.2 * c) • b p.1.1) (incidentPath SurfacePair h w) 0 := by
  constructor
  · intro z
    exact hasDerivAt_const (0:ℝ) (vectorEval (s := 18) (by norm_num) z (a 0))
  intro z
  exact hasDerivAt_const (0:ℝ) (vectorEval (s := 18) (by norm_num) z ((1 + (0:ℝ)*c) • b 0))

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
