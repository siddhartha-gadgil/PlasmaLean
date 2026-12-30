/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicGuard

/-! # Spatially homogeneous paths inherit the gate and the momentum cap -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


open scoped ENNReal
namespace Isotropic
open Pulse.Exterior RelBackground Column Pulse.Discrepancy.Exterior


variable {q : Fin 6 → ℝ} {T ρ M N Q : ℝ} {G : ℝ → Cell → Cell} {u : Cell}

/-- No collision can move an initially confined cell past the common gain radius.
The fuel ceiling is independent of the cumulative gain budget. -/
theorem orbit (a : Mild.Source q T ρ M N Q G) (p : 0 ≤ T)
    (init : Box M u) (cap : confined Q u) :
    ∃ f, Solves still ρ G u T f ∧
      ∀ t ∈ Icc 0 T, Box (M+t*N) (f t) ∧ Ceiling fuels M (f t) ∧ confined Q (f t) := by
  let H := fun t v => extendGain p M N G t (guardCell Q M v)
  have g : Gain H a.K T := by
    have e := a.safe.extend p
    refine ⟨e.joint.comp (continuous_fst.prodMk
      ((guardCell_lip Q M).continuous.comp continuous_snd)), fun t ht => ?_⟩
    have j := (e.lip t ht).comp (guardCell_lip Q M)
    rw [mul_one] at j
    exact j
  obtain ⟨f,z⟩ := Mild.solve g stays p ρ u
  have b : ∀ t ∈ Icc 0 T, Box (M+t*N) (f t) :=
    fun _ ht => z.box stays holds g init (fun r hr => a.safe.bounded p hr _) ht
  have e (t : ℝ) (ht : t ∈ Icc 0 T) :
      H t (f t) = G t (guardCell Q M (f t)) := by
    unfold H
    rw [Mild.extend_eq p ht, (guardCell_box Q M (b t ht)).fix]
  have c (t : ℝ) (ht : t ∈ Icc 0 T) : Ceiling fuels M (f t) := by
    refine protected_box reactive_meas z g a.safe.start.le a.safe.loss
      (Eventually.mono init fun _ h _ => h) ?_ t ht
    intro r hr
    rw [e r hr]
    exact a.consumes r hr _ (guardCell_box Q M (b r hr)) (guardCell_cap Q a.safe.start.le _)
  have d (t : ℝ) (ht : t ∈ Icc 0 T) : confined Q (f t) := by
    have j : ∀ᵐ y ∂Species.μ, y ∈ exterior Q → f t y ∈ Icc 0 0 := by
      refine protected_box (exterior_meas Q) z g le_rfl a.safe.loss ?_ ?_ t ht
      · exact cap.mono fun _ r m => ⟨(r m).ge,(r m).le⟩
      intro r hr
      rw [e r hr,mul_zero]
      exact (a.reach r hr Q le_rfl _ (guardCell_off Q M _)).mono
        fun _ r m => ⟨(r m).ge,(r m).le⟩
    exact j.mono fun _ r m => le_antisymm (r m).2 (r m).1
  refine ⟨f,⟨z.cont,?_⟩,fun t h => ⟨b t h,c t h,d t h⟩⟩
  intro t ht
  rw [z.equation t ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  have i := uIcc_subset_Icc ⟨le_rfl,p⟩ ht hr
  dsimp only
  rw [e r i,guardCell_fix (c r i) (d r i)]

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
