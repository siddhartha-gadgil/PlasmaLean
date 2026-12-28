/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRotateIntegral

/-! # Pricing the electromagnetic field discrepancy in rotated tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rotate
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Transfer Kernel.Local.Reaction Column.Change Column.Sheet Wedge.Remove
open Average (Spacetime)
open scoped ENNReal ContDiff

variable (c : Coordinates) {A R ρ : ℝ} {K : Set Space} {ψ : ℝ × Space → ℝ} {φ : Weight}
variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Column.Realization T e M P D Z L d par angle H l r₀)


def physicalStage (U : Spacetime → Transport.Values) (φ : Weight)
    (m g j : Fin 6 → XP → ℝ) (i : Fin 6) (y : XP) :=
  m i y * (drift masses (charges e) (pull c φ) i U y +
    test (lapWeight angle (pull c φ)) i y) +
    g i y * test (pull c φ) i y + j i y * ‖grad (pull c φ i) (unpack y)‖

def price (U : Spacetime → Transport.Values) (m j : Fin 6 → XP → ℝ) (i : Fin 6) (y : XP) :=
  j i y + m i y * (|charges e i| * fieldGap c r U y.1)

def toPlane (f : Fin 6 → XP → ℝ) (i : Fin 6) (z : Domain) := f i ((change c).symm z)

theorem stage_le (h : ∀ i, ContDiff ℝ ∞ (φ i)) (U : Spacetime → Transport.Values)
    (m g j : Fin 6 → XP → ℝ) (i : Fin 6) (y : XP) (p : 0 ≤ m i y) :
    physicalStage c (angle:=angle) (e:=e) U φ m g j i y ≤
      stage (planar r i) (diffusive (angle i)) (toPlane c m i) (toPlane c g i)
        (toPlane c (price c r U m j) i) (φ i) (change c y) := by
  have b := bound c r h U i y
  simp only [physicalStage,grad_pull c h,stage,toPlane,MeasurableEquiv.symm_apply_apply,price]
  change m i y * _ + g i y * φ i (frame c (unpack y)) + _ ≤
    m i y * Wedge.Remove.action _ _ _ (frame c (unpack y)) +
    g i y * φ i (frame c (unpack y)) + _ * ‖grad (φ i) (frame c (unpack y))‖
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp b).2 p]

theorem total_le (h : Wedge.Remove.Annular (ψ:=ψ) R ρ φ) (k : MeasurableSet K)
    (U : Spacetime → Transport.Values) (m g j : Fin 6 → XP → ℝ)
    (p : ∀ i, ∀ᵐ y ∂sectionMeasure A (physical c K) (closedBall 0 (2*R)), 0 ≤ m i y)
    (left : ∀ i, Integrable (physicalStage c (angle:=angle) (e:=e) U φ m g j i)
      (sectionMeasure A (physical c K) (closedBall 0 (2*R))))
    (right : ∀ i, Integrable (stage (planar r i) (diffusive (angle i)) (toPlane c m i)
      (toPlane c g i) (toPlane c (price c r U m j) i) (φ i)) (Wedge.Remove.region A K)) :
    (∑ i, ∫ y, physicalStage c (angle:=angle) (e:=e) U φ m g j i y
      ∂sectionMeasure A (physical c K) (closedBall 0 (2*R))) ≤
      Wedge.Remove.total A K (planar r) (fun i => diffusive (angle i)) (toPlane c m)
        (toPlane c g) (toPlane c (price c r U m j)) φ := by
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨u,v⟩ := iterated_transfer c k (right i) (R:=2*R) (by
    intro z o
    obtain ⟨a,b,d⟩ := action_off (angle i) (planar r i)
      (f:=φ i) (fun x e => (h.support i x e).2.1) z o
    simp [stage,a,b,d])
  exact (integral_mono_ae (left i) u ((p i).mono fun y py =>
    stage_le c r h.smooth U m g j i y py)).trans_eq v

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rotate
