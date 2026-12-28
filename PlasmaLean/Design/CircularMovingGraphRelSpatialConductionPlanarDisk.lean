/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarProjected

/-! # Normalized transverse tests for three-dimensional currents -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl
open Forms Fields.QSRank
variable {Ψ : Space ≃ₜ Space} {j : CurvedFace} {A B : ℝ → ℝ → ℝ} {q : AnglePoint}

def axes (Ψ : Space ≃ₜ Space) (j : CurvedFace) (q : AnglePoint) (x : Space) : Space :=
  !₂[⟪x,firstAxis Ψ j q⟫,⟪x,secondAxis Ψ j q⟫,⟪x,outward Ψ j q⟫]

theorem axes_rotation (reg : RegularMove Ψ) (j : CurvedFace) (emb : EmbeddedTorus A B)
    (eq : movedPoint Ψ j = torusMap A B) (q : AnglePoint) :
    ∃ O : Space ≃ₗᵢ[ℝ] Space, ∀ x, axes Ψ j q x = O x := by
  obtain ⟨a,_,_,k,_⟩ := coordinates reg j emb eq q
  exact ⟨a.O,fun x => (k (fun _ => x)).symm⟩

def window (t z : ℝ) := if |z| < t then (1 : ℝ) else 0

/-- Unit-mass averaging in the tangential plane, restricted to the
physical light cone in the normal direction. -/
def disk (Ψ : Space ≃ₜ Space) (j : CurvedFace) (q : AnglePoint) (t : ℝ) (x : Space) :=
  diskLift (window t) (axes Ψ j q x)

theorem disk_bounded :
    ∃ C ≥ (0:ℝ), ∀ Ψ j q t x, ‖disk Ψ j q t x‖ ≤ C := by
  have c : Continuous (diskBump.normed volume) :=
    (diskBump.contDiff_normed (n:=1)).continuous
  obtain ⟨a,h⟩ := (isCompact_closedBall (0:Cone.Tangent) 1).exists_bound_of_continuousOn
    c.continuousOn
  refine ⟨max a 0,le_max_right _ _,?_⟩
  intro Ψ j q t x
  by_cases p : disk Ψ j q t x = 0
  · rw [p,norm_zero]
    exact le_max_right _ _
  have k := h _ (mem_closedBall_zero_iff.mpr (disk_inside p))
  unfold disk diskLift window
  split
  · rw [mul_one]
    exact k.trans (le_max_left _ _)
  rw [mul_zero,norm_zero]
  exact le_max_right _ _

theorem disk_support (rot : ∃ O : Space ≃ₗᵢ[ℝ] Space, ∀ x, axes Ψ j q x = O x)
    {t : ℝ} (ht : t ≤ T) {x : Space} (d : disk Ψ j q t x ≠ 0) :
    x ∈ closedBall (0:Space) (1+T) := by
  obtain ⟨O,eq⟩ := rot
  have a := disk_inside d
  have b : |axes Ψ j q x 2| < t := by
    by_contra n
    exact d (by simp [disk,diskLift,window,n])
  rw [mem_closedBall_zero_iff,← O.norm_map x,← eq]
  have g := stack_norm (lateral (axes Ψ j q x)) (axes Ψ j q x 2)
  rw [stack_lateral] at g
  have k := b.le.trans ht
  have r := (abs_nonneg _).trans k
  nlinarith [sq_abs (axes Ψ j q x 2),sq_le_sq₀ (abs_nonneg _) r |>.mpr k,
    sq_le_sq₀ (norm_nonneg _) zero_le_one |>.mpr a]

theorem disk_reduces (rot : ∃ O : Space ≃ₗᵢ[ℝ] Space, ∀ x, axes Ψ j q x = O x)
    (u : Realization T e M P D Z L d par angle H l r₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x in closedBall (0:Space) (1+T),
      disk Ψ j q t x * normalCurrent u (t,⟪x,outward Ψ j q⟫) 1) =
        signal e L (linePhase u.b u.g) t := by
  have off (x : Space) := disk_support rot ht.2 (x := x)
  obtain ⟨O,eq⟩ := rot
  let f (z : ℝ) := normalCurrent u (t,z) 1
  have reg := Plane.regular_current u T
  obtain ⟨C,b⟩ := reg.bound
  have int : IntegrableOn f (Ioo (-t) t) := by
    have me : Measurable f := (PiLp.continuous_apply 2 _ 1).measurable.comp
      (reg.meas.comp (measurable_const.prodMk measurable_id))
    exact Integrable.of_bound me.aestronglyMeasurable C
      (.of_forall fun z => (PiLp.norm_apply_le _ _).trans (b t ht z))
  have win : (fun z => window t z * f z) = (Ioo (-t) t).indicator f := by
    ext z
    simp [window,indicator,abs_lt]
  have it : Integrable (fun z => window t z * f z) := by
    rw [win]
    exact int.integrable_indicator measurableSet_Ioo
  let g (x : Space) := diskLift (window t) x * f (x 2)
  have lead : (fun x => disk Ψ j q t x * normalCurrent u (t,⟪x,outward Ψ j q⟫) 1)
      = (fun x => g (O x)) := by
    funext x
    rw [← eq]
    rfl
  rw [lead,setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_),
    O.measurePreserving.integral_comp O.toMeasurableEquiv.measurableEmbedding g]
  · unfold g
    rw [disk_integral it,win,integral_indicator measurableSet_Ioo]
    rfl
  rw [← eq]
  change disk Ψ j q t x * _ = 0
  rw [not_ne_iff.mp (mt (off x) hx),zero_mul]

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
