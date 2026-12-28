/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellExtension

/-! # The rotated planar trajectory solves Maxwell on every compact section -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Column Column.Change Column.Sheet Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open Cone (Tangent)
open scoped RealInnerProductSpace ContDiff ENNReal

variable {T e M P D Z L t : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable (c : Coordinates) {K : Set Space} {R : ℝ}

theorem finite_phase (k : IsCompact K) (t R : ℝ) :
    FinitePhase t R K (phases r c) := by
  have : IsFiniteMeasure (volume.restrict (sectionSet t K)) :=
    Comparison.section_finite t k
  have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  intro i
  have m : Measurable (phases r c i) := (c.limit_box r i).1
  refine Integrable.of_bound m.aestronglyMeasurable r.C ?_
  filter_upwards with y
  have u := (c.limit_box r i).2 y.1 y.2
  rw [phases,Real.norm_of_nonneg u.1]
  exact u.2

theorem integrals (ht : t ∈ Icc 0 T) (k : IsCompact K) :
    Integrals t K (lift c (signalE r)) (lift c (signalB r))
      0 (trace c H) (fun x => c.vector (signalE r) (t,x))
      (fun x => c.vector (signalB r) (t,x)) := by
  let B := D + drivenEnvelope e M P D T par
  have a : Regular T (signalE r) :=
    ⟨(signal_meas r).1,B,fun y hy z => (signal_bound r y hy z).1⟩
  have b : Regular T (signalB r) :=
    ⟨(signal_meas r).2,B,fun y hy z => (signal_bound r y hy z).2⟩
  exact ⟨field_integral c a ht.2 k,field_integral c b ht.2 k,integrable_zero _ _ _,
    face_integral c r.incident k,last_integral c a ht k,last_integral c b ht k⟩

/-- The actual charged phase and the planar signal satisfy the signed
Maxwell laws with both time faces, even when the momentum set is enlarged. -/
theorem solution (ht : t ∈ Icc 0 T) (k : IsCompact K) (h : L ≤ R) :
    Maxwell.Solution t R K masses (charges e) (phases r c)
      (lift c (signalE r)) (lift c (signalB r)) 0 (trace c H)
      (fun x => c.vector (signalE r) (t,x)) (fun x => c.vector (signalB r) (t,x)) := by
  refine ⟨finite_phase r c k t R,integrals r c ht k,?_⟩
  obtain ⟨u,v⟩ := enlarge (F := phases r c) h (c.phase_off r) masses (charges e)
  rw [u,v]
  exact congr_laws (actual r c ht k) (lifted_identified r c ht.2 _) (terminal r c ht)

/-- Equivalent terminal representatives given by the explicit characteristic formulas. -/
theorem explicit_solution (ht : t ∈ Icc 0 T) (k : IsCompact K) (h : L ≤ R) :
    Maxwell.Solution t R K masses (charges e) (phases r c)
      (lift c (signalE r)) (lift c (signalB r)) 0 (trace c H)
      (trace c (fun z => Line.electric H (normalCurrent r) (t,z)))
      (trace c (fun z => Line.magnetic H (normalCurrent r) (t,z))) := by
  have a := integrals r c ht k
  have z := terminal r c ht
  refine ⟨finite_phase r c k t R,⟨a.ele,a.mag,a.initE,a.initB,?_,?_⟩,?_⟩
  · exact a.lastE.congr (ae_restrict_of_ae (z.mono fun _ y => y.1.symm))
  · exact a.lastB.congr (ae_restrict_of_ae (z.mono fun _ y => y.2.symm))
  obtain ⟨u,v⟩ := enlarge (F := phases r c) h (c.phase_off r) masses (charges e)
  rw [u,v]
  exact signals r c ht k

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
