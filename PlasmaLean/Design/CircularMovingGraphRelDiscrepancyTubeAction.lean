/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyTube

/-! # Transfer the reaction cost and the signed adjoint through the moving frame -/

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

variable (a : Tube c r D R K U M m f)
include a

theorem Tube.reaction (q : Packet.Discrepancy T L C m)
    (ψ : ℝ × Space → ℝ) (W : Fin 6 → ℝ → ℝ) (J : ℝ) :
    form (zone T (physical c D) L) (probe (rescale c J ψ) W) M =
      J * Packet.reaction T D W m ψ := by
  have g := preserves c T a.compact.measurableSet
  have k := (position c).isCompact_preimage.mpr a.compact
  unfold form Packet.reaction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let F := fun z : Domain => ψ (Wedge.Remove.location z) * W i ‖z.2.2‖ * m i z
  have r' : (∫ y, F (change c y) ∂zone T (physical c D) L) =
      ∫ z, F z ∂Wedge.Remove.region T D := by
    apply Eq.trans _ (g.integral_comp (change c).measurableEmbedding F)
    refine (section_extend (F:=fun y => F (change c y)) measurableSet_closedBall
      (subset_univ _) ?_).2
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (section_meas T k.measurableSet))] with y hy v
    have z : (change c y).1 ∈ Ioc 0 T := ⟨hy.1.1,hy.1.2.le⟩
    exact mul_eq_zero_of_right _ (by_contra fun l => v
      (mem_closedBall_zero_iff.mpr ((momentum_norm c y).symm.trans_le (q.support i _ z l).2)))
  rw [← r',← integral_const_mul]
  apply integral_congr_ae
  have v : (zone T (physical c D) (2*R)).restrict (Prod.snd ⁻¹' closedBall 0 L) =
      zone T (physical c D) L :=
    section_restrict measurableSet_closedBall (closedBall_subset_closedBall a.cap)
  rw [← v]
  filter_upwards [ae_restrict_of_ae (a.phase i)] with y h
  simp only [probe,rescale,F,frame_location,momentum_norm,h,mul_assoc]

theorem Tube.adjoint (q : Packet.Discrepancy T L C m)
    (b : Wedge.Remove.Annular (ψ:=ψ) R ρ φ)
    (localTest : Discrepancy.Comparison.Local T (physical c D) (2*R) (pull c φ))
    (i : ∀ j, Integrable (stage (planar r j) (diffusive (angle j)) (m j) 0 (Packet.kick e f m j)
      (φ j)) (Wedge.Remove.region T D)) :
    form (zone T (physical c D) L)
      (adjointLimit masses (charges e) angle U (pull c φ)) M ≤
      Packet.adjoint r f D m φ := by
  unfold form Packet.adjoint Wedge.Remove.total
  apply Finset.sum_le_sum
  intro j _
  let V := adjointLimit masses (charges e) angle U (pull c φ) j
  have v : (∫ y, V y * M j y ∂zone T (physical c D) L) =
      ∫ y, V y * M j y ∂zone T (physical c D) (2*R) := by
    refine (section_extend (F:=fun y => V y * M j y) measurableSet_closedBall
      (closedBall_subset_closedBall a.cap) ?_).2
    filter_upwards [a.local_bound c r q j] with y h o
    exact mul_eq_zero_of_right _ (by_contra fun t => o (mem_closedBall_zero_iff.mpr (h.2 t)))
  obtain ⟨w,u⟩ := iterated_transfer c a.compact.measurableSet (i j) (R:=2*R) (by
    intro z o
    obtain ⟨v,_,d⟩ := action_off (angle j) (planar r j)
      (f:=φ j) (fun x e => (b.support j x e).2.1) z o
    simp [stage,v,d])
  have t := a.local_bound c r q j
  erw [v,← u]
  apply integral_mono_ae ((a.dual localTest j).mul_bdd (a.measurable j).aestronglyMeasurable
    (c:=C) (t.mono fun _ h => (Real.norm_of_nonneg h.1.1).trans_le h.1.2)) w
  filter_upwards [t,a.phase j,Measure.quasiMeasurePreserving_fst.ae a.field] with y h g e₁
  have l := (abs_le.mp (bound c r b.smooth U j y)).2
  change V y - Wedge.Remove.action _ _ _ (change c y) ≤ _ at l
  have s := mul_le_mul_of_nonneg_left l h.1.1
  rw [e₁] at s
  simp only [stage,Pi.zero_apply,zero_mul,add_zero,Packet.kick,frame_location,← g]
  change V y * M j y ≤ _ + _ * ‖grad (φ j) (frame c (unpack y))‖
  linarith only [s]

end Rotate

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
