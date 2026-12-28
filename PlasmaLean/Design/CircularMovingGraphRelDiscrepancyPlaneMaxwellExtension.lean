/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellTerminal
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLightPair

/-! # The local Maxwell integrals and extension in momentum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Column Column.Change Column.Sheet Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open Cone (Tangent)
open scoped RealInnerProductSpace ContDiff ENNReal

variable {R L : ℝ} {F : Fin 6 → XP → ℝ}

theorem enlarge (h : L ≤ R) (o : ∀ i x p, p ∉ closedBall (0:Space) L → F i (x,p) = 0)
    (m q : Fin 6 → ℝ) :
    densityOf q R F = densityOf q L F ∧ currentOf m q R F = currentOf m q L F := by
  have z (i x p) (hp : p ∉ closedBall (0:Space) R) : F i (x,p) = 0 :=
    o i x p (fun j => hp (closedBall_subset_closedBall h j))
  constructor
  · funext x
    unfold densityOf
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by
      rw [z i x p hp,zero_mul]),setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => by rw [o i x p hp,zero_mul])]
  funext x
  unfold currentOf
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by
    rw [z i x p hp,zero_smul]),setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun p hp => by rw [o i x p hp,zero_smul])]

variable (c : Coordinates) {K : Set Space} {t T : ℝ}

theorem field_integral {X : ℝ × ℝ → Space} (u : Regular T X) (ht : t ≤ T)
    (k : IsCompact K) : Integrable (lift c X) (tube t K) := by
  have : IsFiniteMeasure (tube t K) := Comparison.section_finite t k
  obtain ⟨C,b⟩ := u.bound
  have m : Measurable c.normalPoint := by unfold Coordinates.normalPoint Coordinates.axial; fun_prop
  refine Integrable.of_bound (c.O.symm.continuous.measurable.comp
    (u.meas.comp m)).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (section_meas t k.measurableSet)] with x hx
  change ‖c.O.symm (X (c.normalPoint x))‖ ≤ C
  rw [c.O.symm.norm_map]
  exact b _ ⟨hx.1.1.le,hx.1.2.le.trans ht⟩ _

theorem face_integral {A : ℝ → Space} {B : ℝ} (u : Line.Incident A B) (k : IsCompact K) :
    IntegrableOn (trace c A) K := by
  refine IntegrableOn.of_bound k.measure_lt_top
    (c.O.symm.continuous.measurable.comp
      (u.1.comp c.frame.measurable.snd)).aestronglyMeasurable B ?_
  filter_upwards with x
  change ‖c.O.symm (A (c.axial x))‖ ≤ B
  rw [c.O.symm.norm_map]
  exact u.2 _

theorem last_integral {X : ℝ × ℝ → Space} (u : Regular T X) (ht : t ∈ Icc 0 T)
    (k : IsCompact K) : IntegrableOn (fun x => c.vector X (t,x)) K := by
  obtain ⟨C,a⟩ := u.bound
  exact face_integral c (A := fun z => X (t,z)) (B := C)
    ⟨u.meas.comp (measurable_const.prodMk measurable_id),a t ht⟩ k

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
