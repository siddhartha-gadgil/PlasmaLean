/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastExact

/-! # Defect of a local radial evolution along the physical pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

open MaxwellGroup Discrepancy.Comparison
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {ν₀ : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (ν₀ i)}
    {pm : ∀ i, 0 < m i} {κ : MaxwellGroup.Kernel} {p : 0 ≤ T} {D H : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}
    {φ χ : Weight}
variable {L K η t : ℝ}

theorem RadialTrial.jump_zero (g : RadialTrial χ) (n : Fin 6 → ℝ → ℝ) (δ t : ℝ) :
    jump n δ (eval χ t) = 0 := by
  funext z
  let θ := angularStep (n z.2.1 ‖z.2.2‖) δ
  have e (j : Turn) : eval χ t (z.1,z.2.1,Bath.turn θ j z.2.2) = eval χ t z :=
    g.isotropic _ _ _ _ _ ((turnLinear θ j).norm_map _)
  change ((∑ j : Turn, eval χ t (z.1,z.2.1,Bath.turn θ j z.2.2))/6 - eval χ t z)/δ = 0
  simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,nsmul_eq_mul]
  ring_nf

theorem radial_defect (g : RadialTrial χ) (a : Source q T ρ M N P G)
    (h : ∀ i, Measurable (ν₀ i)) (pm : ∀ i, 0 < m i)
    (D H : Flight.Field) (δ t : ℝ) (f : ℝ → Total)
    (k : Cost G q T ρ M N P L K)
    (x : MemLp (⇑(f t)) 2 ν) (s : Truncated L (f t))
    (y : MemLp (⇑(g.test.density t)) 2 ν) (r : Truncated L (g.test.density t))
    (err : Bound (collision a t (g.test.density t) - timeSlope χ t) η) :
    let d := g.test.density
    let l := (stream_test m q D H g.smooth g.compact pm).density
    Bound (⇑(residual a h δ f d l t) - drag χ m q D H t)
      (K * size (⇑(f t-d t)) + η) := by
  intro d l
  have e := (k a t _ _ x y s r).add err
  have z : size (⇑(f t-d t)) = size (⇑(f t) - ⇑(d t)) :=
    congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_sub ..))
  rw [z]
  apply e.congr
  have j := defect_ae a h m pm D H δ f g.smooth g.compact t
  apply EventuallyEq.trans _ (j.symm.sub (EventuallyEq.refl _ _))
  rw [Angular.defect,g.jump_zero]
  change collision a t (f t) - collision a t (d t) +
      (collision a t (d t) - timeSlope χ t) =ᵐ[ν]
    collision a t (f t) + 0 - eval (stream m q D H χ) t -
      (timeSlope χ t - eval (stream m q D H χ) t)
  exact EventuallyEq.of_eq (by abel)

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
