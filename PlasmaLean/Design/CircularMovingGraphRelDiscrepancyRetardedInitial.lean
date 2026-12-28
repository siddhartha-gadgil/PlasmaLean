/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedCell

/-! # Rotation and integration of the common launch term -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
open Column Sheet Rel.Kernel Rel.Kernel.Local.Reaction
variable (c : Coordinates) {q : Fin 6 → ℝ} {ψ : ℝ × Space → ℝ}

theorem rotate_initial (j : Species.Momentum → ℝ) (u : Cell) :
    integralTest j (rotate c.O u) = integralTest (rotated c j) u := by
  have emb := (MeasurableEquiv.refl (Fin 6)).measurableEmbedding.prodMap
    c.O.toHomeomorph.measurableEmbedding
  refine Eq.trans ?_ ((preserving c.O).integral_comp emb _)
  apply integral_congr_ae
  filter_upwards [rotate_ae c.O u] with y h
  simp only [h,rotated,Prod.map_fst,Prod.map_snd,c.O.symm_apply_apply,id_eq]
  rfl

theorem launch_int (l r : Seed q) (Z : ℝ) (j : Species.Momentum → ℝ)
    (s : Continuous ψ) (k : HasCompactSupport ψ) :
    Integrable (fun x => integralTest j (lineLaunch l r Z (c.axial x)) * ψ (0,x)) := by
  have q : Continuous (fun x => ψ (0,x)) := s.comp (continuous_const.prodMk continuous_id)
  have g : HasCompactSupport (fun x => ψ (0,x)) := by
    apply HasCompactSupport.intro (k.isCompact.image continuous_snd)
    intro x h
    exact image_eq_zero_of_notMem_tsupport (f:=ψ) fun a => h ⟨_,a,rfl⟩
  have u := q.integrable_of_hasCompactSupport g (μ:=volume)
  have a : Continuous c.axial := by unfold Coordinates.axial; fun_prop
  have d := measurableSet_le a.abs.measurable (measurable_const (a:=Z))
  have b := measurableSet_lt a.measurable (measurable_const (a:=(0:ℝ)))
  refine (((u.const_mul (integralTest j (seedCell l))).indicator (d.inter b) |>.add
    ((u.const_mul (integralTest j (seedCell r))).indicator (d.inter b.compl))).add
      ((u.const_mul (integralTest j 0)).indicator d.compl)).congr ?_
  filter_upwards with x
  by_cases h : |c.axial x| ≤ Z <;> by_cases f : c.axial x < 0 <;>
    simp [lineLaunch,h,f,indicator]

theorem initial_integral (l r : Seed q) (Z : ℝ) (j : Species.Momentum → ℝ)
    (s : Continuous ψ) (k : HasCompactSupport ψ) :
    (∫ x, integralTest j (rotate c.O (lineLaunch l r Z (c.axial x))) * ψ (0,x)) =
      ∫ x, integralTest (rotated c j) (lineLaunch l r Z x) * marginal c ψ (0,x) := by
  simp_rw [rotate_initial]
  let g := fun x => integralTest (rotated c j) (lineLaunch l r Z (c.axial x)) * ψ (0,x)
  have m := c.frame_preserving.symm c.frame
  have d := (m.integrable_comp_emb c.frame.symm.measurableEmbedding).mpr
    (launch_int c l r Z (rotated c j) s k)
  refine (m.integral_comp c.frame.symm.measurableEmbedding g).symm.trans
    ((integral_prod_symm _ d).trans ?_)
  apply integral_congr_ae
  filter_upwards with x
  rw [marginal,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  have h : c.axial (c.frame.symm (v,x)) = x := congrArg Prod.snd (c.frame.apply_symm_apply (v,x))
  change integralTest (rotated c j) (lineLaunch l r Z (c.axial (c.frame.symm (v,x)))) *
    ψ (0,c.frame.symm (v,x)) = _
  rw [h]
  rfl
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
