/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyTubeAction
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketIntegrable

/-! # The gradient cost in normal and transverse coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
open Average (Spacetime)

namespace Discrepancy

namespace Rotate

open Column Column.Change Column.Sheet Wedge Wedge.Remove Planar
open Rel.Kernel Rel.Kernel.Local.Reaction Translate
open Discrepancy.Comparison (zone form adjointLimit Absolute)

variable {T e B P N Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (c : Coordinates) (r : Realization T e B P N Z L d par angle H l r₀)
    {ρ ε K J R C : ℝ} {D : Set Space} {ψ : ℝ × Space → ℝ}
    {W : Fin 6 → ℝ → ℝ} {φ : Weight} {f : Cone.Box}
    {U : Spacetime → Transport.Values} {M : Fin 6 → XP → ℝ}
    {m : Fin 6 → Domain → ℝ} {α : Fin 6 → ℝ}

open Discrepancy.Comparison (Envelope spatialPrice spatialCost)

theorem product_norm (b : ScalePath) (n : ℕ) (i : Fin 6) (y : XP) :
    ‖fderiv ℝ (sliceP (c.spatial r b n i) (unpack y)) y.2‖ =
    ‖Variation.productGrad (b.a n * b.δ n) (b.δ n)
      (speciesPhase r i (change c y).1) ((change c y).2.1 2,(change c y).2.2)‖ := by
  have pa := mul_pos (b.window n).1 (b.positive n)
  unfold Coordinates.spatial
  erw [c.lifted_slice _ (unpack y) (averaged_smooth r i pa (b.positive n) _),c.rotate_norm]
  let x := c.project (unpack y)
  exact congrArg norm (((averaged_smooth r i pa (b.positive n) x.1).differentiable (by simp)
    x.2).hasFDerivAt.comp x.2.2 ((hasFDerivAt_const (𝕜:=ℝ) x.2.1 x.2.2).prodMk
      (hasFDerivAt_id (𝕜:=ℝ) x.2.2))).fderiv

variable (a : Tube c r D R K U M m f)
include a

theorem Tube.gradient (h : Continuous ψ)
    (env : Envelope T (physical c D) (2*R) ε (pull c φ) (rescale c J ψ) W)
    (b : ScalePath) (n : ℕ) (t : b.δ n ≤ ε)
    (g : ∀ i, Integrable (spatialPrice c r (pull c φ) U b n i) (zone T (physical c D) (2*R))) :
    spatialCost c r (zone T (physical c D) (2*R)) (pull c φ) U b n ≤
      J * Packet.gradient r f D W R (b.a n) (b.δ n) ψ := by
  unfold spatialCost Packet.gradient
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have l := Packet.gradientSlot_integrable r f env.weight env.positive (b.window n)
    ⟨b.positive n,t⟩ env.small R a.compact h i
  obtain ⟨u,d⟩ := iterated_transfer c a.compact.measurableSet l (R:=2*R) (by
    intro z o
    exact ite_eq_right fun v => o (mem_closedBall_zero_iff.mpr v))
  rw [iterated_eq l] at d
  rw [← d,← integral_const_mul]
  apply integral_mono_ae (g i) (u.const_mul J)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae a.field,env.bound i,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_closedBall)]
    with y v j s
  have p := mul_nonneg (abs_nonneg (charges e i)) (gap_nonneg c r U y.1)
  have z : ‖(change c y).2.2‖ ≤ 2*R :=
    (momentum_norm c y).trans_le (mem_closedBall_zero_iff.mp s)
  simp only [spatialPrice,Packet.gradientSlot,ite_eq_left z]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right j p) (norm_nonneg _))
  rw [product_norm c r,frame_location,momentum_norm,← v]
  simp only [probe,rescale,mul_assoc,le_refl]

end Rotate

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
