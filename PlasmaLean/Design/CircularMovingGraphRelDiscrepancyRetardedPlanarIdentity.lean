/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedEquationInt

/-! # Lower-dimensional weak identity for a transverse marginal -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
open Column Sheet Rel.Kernel Rel.Kernel.Local.Reaction Rel.Transfer
variable (c : Coordinates) {q : Fin 6 → ℝ} {t T R L C e Z : ℝ} {j : Species.Momentum → ℝ}
    {rate : Fin 6 → ℝ → ℝ} {F Q : LineSlots}
    {d : Calibrated} {P : Parameters} {E B : ℝ × ℝ → Space} {l r : Seed q}
    {ψ : ℝ × Space → ℝ}

theorem lower_identity (w : Kinetic.Bounds T C L P (lineLaunch l r Z) F)
    (tl : t ≤ T) (src : Change.SourceRep T L d P F Q) (lr : L ≤ R)
    (off : ∀ i z p, p ∉ closedBall (0:Space) R → Q i z p = 0)
    (a : Sample.Singular L rate)
    (law : Kinetic.Tested t e L d P (fun i p => rate i ‖p‖) E B (lineLaunch l r Z) F)
    (h : Kinetic.Probe j) (s : ContDiff ℝ 1 ψ) (k : HasCompactSupport ψ)
    (v : ∀ x, ψ (t,x) = 0) :
    (∫ z, ∑ i, ∫ p in closedBall (0:Space) R,
        transverseAction c e rate E B (Change.density L F) Q ψ j z (i,p) ∂volume ∂Planar.slab t) =
      -(∫ x, integralTest j (rotate c.O (lineLaunch l r Z (c.axial x))) * ψ (0,x)) := by
  have van (x : ℝ) : marginal c ψ (t,x) = 0 := by simp [marginal,slice,v]
  have b := law _ (rotated_probe c h) _ _ _ (marginal_partials c s k)
    (marginal_window c k t) van
  have m : Planar.slab t ≤ Planar.slab T :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right tl) le_rfl) le_rfl
  have eq := integral_sub b.source b.kinetic
  rw [b.eq] at eq
  rw [initial_integral c l r Z j s.continuous k]
  refine Eq.trans (integral_congr_ae ?_) (eq.trans ?_)
  · filter_upwards [ae_mono m w.packed,ae_mono m src.eq] with z hz zz
    have q := cell_identity hz (rotated_probe c h) a e E B
      (fun i => Change.density_slot w.phase i L z) zz
      (int_source src (rotated_probe c h) z) (R:=R)
      (fun i p n => ⟨indicator_of_notMem (fun hp => n (closedBall_subset_closedBall lr hp)) _,
        off i z p n⟩) (marginal c ψ) (marginal c (component ψ (1,0)))
        (marginal c (component ψ (0,axisDir c)))
    exact q.trans (by rw [sub_neg_eq_add,add_comm]; rfl)
  rw [add_comm,sub_add_cancel_left]
  rfl
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
