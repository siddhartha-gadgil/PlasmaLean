/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRotate

/-! # Transport of drift, angular diffusion and momentum gradients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rotate
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Transfer Kernel.Local.Reaction Column.Change Column.Sheet Wedge.Remove
open Average (Spacetime)
open scoped ENNReal ContDiff

variable (c : Coordinates) {φ : Weight}

theorem grad_pull (h : ∀ i, ContDiff ℝ ∞ (φ i)) (i : Fin 6) (z : Domain) :
    ‖grad (pull c φ i) z‖ = ‖grad (φ i) (frame c z)‖ := by
  have j := (((h i).differentiable (by simp) _).hasFDerivAt.comp z (frame_deriv c z)).fderiv
  rw [grad,pull,j,← c.rotate_norm (grad (φ i) (frame c z))]
  congr 1
  ext v
  simp [linear,embed,grad]

theorem lap_pull (h : ∀ i, ContDiff ℝ ∞ (φ i)) (angle : Fin 6 → ℝ → ℝ)
    (i : Fin 6) (z : Domain) :
    lapWeight angle (pull c φ) i z =
      diffusive (angle i) (sliceP (φ i) (frame c z)) (frame c z).2.2 := by
  have a : ContDiff ℝ ∞ (sliceP (φ i) (frame c z)) :=
    (h i).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  unfold diffusive
  rw [show (frame c z).2.2 = c.O z.2.2 from rfl,← lap_rotate c.O c.proper a z.2.2]
  simp only [frame_eq,c.O.norm_map]
  rfl

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Column.Realization T e M P D Z L d par angle H l r₀)

theorem driver (i : Fin 6) (z : Domain) :
    linear c (1,c.driver r i z) = (1,planar r i (frame c z)) := by
  change ((1:ℝ),c.O (c.driver r i z).1,c.O (c.driver r i z).2) = _
  simp only [Coordinates.driver,planar,Wedge.Remove.field,Coordinates.vector,frame_eq,position_eq,
    Coordinates.axial,map_smul,map_add,c.proper,c.velocity,LinearIsometryEquiv.apply_symm_apply]

theorem stream (h : ∀ i, ContDiff ℝ ∞ (φ i)) (i : Fin 6) (z : Domain) :
    fderiv ℝ (pull c φ i) z (1,c.driver r i z) =
      fderiv ℝ (φ i) (frame c z) (1,planar r i (frame c z)) := by
  rw [pull,(((h i).differentiable (by simp) _).hasFDerivAt.comp z (frame_deriv c z)).fderiv,
    ContinuousLinearMap.comp_apply,driver]

theorem bound (h : ∀ i, ContDiff ℝ ∞ (φ i)) (U : Spacetime → Transport.Values)
    (i : Fin 6) (y : XP) :
    |drift masses (charges e) (pull c φ) i U y + test (lapWeight angle (pull c φ)) i y -
      Wedge.Remove.action (planar r i) (diffusive (angle i)) (φ i) (frame c (unpack y))| ≤
      |charges e i| * fieldGap c r U y.1 * ‖grad (φ i) (frame c (unpack y))‖ := by
  have j := stream_gap c r U (pull c φ) i y
  rw [stream c r h,grad_pull c h] at j
  change |drift _ _ _ _ _ _ + lapWeight _ _ _ (unpack y) - _| ≤ _
  rw [lap_pull c h,Wedge.Remove.action,add_sub_add_right_eq_sub]
  exact j

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rotate
