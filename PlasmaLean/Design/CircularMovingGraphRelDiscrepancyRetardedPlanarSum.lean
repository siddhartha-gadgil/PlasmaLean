/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedPlanarMeasure

/-! # Sum of all phase pairings as an integral in the normal plane -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
open Column Sheet Rel.Kernel.Local.Reaction
attribute [local instance] slab_finite
variable (c : Coordinates) {t R : ℝ} {D : Set Space}
    {ψ : ℝ × Space → ℝ} {j : Species.Momentum → ℝ}
    {e : ℝ} {rate : Fin 6 → ℝ → ℝ} {E B : ℝ × ℝ → Space} {F Q : LineSlots}

def transverseAction (e : ℝ) (rate : Fin 6 → ℝ → ℝ) (E B : ℝ × ℝ → Space)
    (F Q : LineSlots) (ψ : ℝ × Space → ℝ) (j : Species.Momentum → ℝ) :=
  planeAction e rate E B F Q (marginal c ψ) (marginal c (component ψ (1,0)))
    (marginal c (component ψ (0,axisDir c))) (rotated c j)

theorem pair_section (h : IsCompact D) (s : Kinetic.Probe j) (a : ContDiff ℝ 1 ψ)
    (k : HasCompactSupport ψ)
    (loc : ∀ z, z.1 ∈ Icc 0 t → ψ z ≠ 0 → z.2 ∈ D)
    (i : Fin 6) (u : Integrable (pair c e rate E B F Q ψ j i) (phaseMeasure t R D)) :
    let J := fun x : (ℝ × ℝ) × Space => transverseAction c e rate E B F Q ψ j x.1 (i,x.2)
    Integrable J ((Planar.slab t).prod (volume.restrict (closedBall 0 R))) ∧
    (∫ y, pair c e rate E B F Q ψ j i y ∂phaseMeasure t R D) =
      ∫ z, J z ∂(Planar.slab t).prod (volume.restrict (closedBall 0 R)) := by
  have off (y : XP) (hy : y.1.fst ∈ Ioo 0 t) (hu : y.1.snd ∉ D) :
      pair c e rate E B F Q ψ j i y = 0 := by
    have l : ψ =ᶠ[𝓝 (y.1.fst,y.1.snd)] (fun _ => 0) := by
      filter_upwards [continuous_fst.continuousAt.eventually (Icc_mem_nhds hy.1 hy.2),
        continuous_snd.continuousAt.eventually (h.isClosed.isOpen_compl.mem_nhds hu)] with z w v
      exact Classical.byContradiction fun d => v (loc z w d)
    let x := (y.1.fst,y.1.snd)
    change pair c e rate E B F Q ψ j i (WithLp.toLp 2 x,y.2) = _
    unfold pair
    rw [tensor_equation s a,component]
    simp only [x,l.eq_of_nhds,l.fderiv_eq,fderiv_const_apply,mul_zero,add_zero]
    exact mul_zero _
  have d := lift_integral c h.measurableSet u off
  have eq (z : (ℝ × ℝ) × Space) :
      (∫ v, pair c e rate E B F Q ψ j i (WithLp.toLp 2 (slice c z.1 v),c.O.symm z.2)) =
      transverseAction c e rate E B F Q ψ j z.1 (i,z.2) := by
    rw [pair_integral c s a k,c.O.apply_symm_apply]
    rfl
  simp only [eq] at d
  exact d

theorem pair_sum (h : IsCompact D) (s : Kinetic.Probe j) (a : ContDiff ℝ 1 ψ)
    (k : HasCompactSupport ψ)
    (loc : ∀ z, z.1 ∈ Icc 0 t → ψ z ≠ 0 → z.2 ∈ D)
    (u : ∀ i, Integrable (pair c e rate E B F Q ψ j i) (phaseMeasure t R D)) :
    (∑ i, ∫ y, pair c e rate E B F Q ψ j i y ∂phaseMeasure t R D) =
      ∫ z, ∑ i, ∫ p in closedBall (0:Space) R,
        transverseAction c e rate E B F Q ψ j z (i,p) ∂volume ∂Planar.slab t := by
  have w (i) := pair_section c h s a k loc i (u i)
  refine (Finset.sum_congr rfl (fun i _ => (w i).2.trans (integral_prod _ (w i).1))).trans ?_
  exact (integral_finsetSum _ (fun i _ => (w i).1.integral_prod_left)).symm
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
