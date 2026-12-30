/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditShapeBootstrap

/-! # An invertible shifted shape operator on H¹⁹ → H¹⁸ -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ShapeAudit

open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PhaseData Stress Metric Persist RotationSeries
open Frequency CoilControl.SmoothBoundary CurvedFace ShapeDerivative TraceProduct
open scoped RealInnerProductSpace ContDiff

variable {i o : CurvedFace} {h k : Label} {K : Set Space} [CompactSpace ↥K]
  {n : ℕ} {μ : ℝ}

variable {r : ℕ}
open Frequency

namespace Region
variable (e : Region i o) {L M : Pair →L[ℝ] Pair}

theorem shifted (a : e.Rows L) (b : ∀ x, Shift i o 18 x (M x)) :
    ∃ u : Energy i o 18, u.A = pressureForm (areaPair i o 1) L M := by
  have shift := fun x => show synthesis 18 (M x).1 = massShift i (synthesis 19 x.1) ∧
      synthesis 18 (M x).2 = massShift o (synthesis 19 x.2) from b x
  have gram (x z : Pair) :
      pressureForm (areaPair i o 1) L M x z = totalEnergy (e.shape x) (e.shape z) := by
    rw [pressureForm_apply,shifted_energy e.oi e.oo e.axis e.ci e.co e.nest (areaPair i o 1) L M
      (fun x => synthesis 19 x.1) (fun x => synthesis 19 x.2)
      (fun y => synthesis 18 y.1) (fun y => synthesis 18 y.2)
      (fun x => synthesis_continuous (by norm_num) x.1)
      (fun x => synthesis_continuous (by norm_num) x.2) 1 (fun _ _ => rfl)
      e.shape a shift,neg_mul,neg_neg,one_mul]
  refine ⟨⟨by norm_num,_,?_,?_,e.shape,gram⟩,rfl⟩
  · intro x z
    have m : areaPair i o 1 x (M z) = areaPair i o 1 z (M x) := by
      rw [pairing_eq,pairing_eq,(shift z).1,(shift z).2,(shift x).1,(shift x).2,
        massShift_symm i (synthesis_continuous (by norm_num) x.1)
          (synthesis_continuous (by norm_num) z.1),
        massShift_symm o (synthesis_continuous (by norm_num) x.2)
          (synthesis_continuous (by norm_num) z.2)]
    rw [pressureForm_apply,pressureForm_apply,sub_apply,
      sub_apply,map_sub,map_sub,m,e.symmetric a]
  · intro x
    exact ((pairing_right (r := 18) (by norm_num) i o 1 x).comp (L-M).continuous).neg

theorem invertible (a : e.Rows L) (b : ∀ x, Shift i o 18 x (M x)) :
    (L - M).IsInvertible := by
  obtain ⟨u,g⟩ := e.shifted a b
  have inj : Function.Injective (L-M) := by
    intro x y h
    by_contra n
    have p := u.pos _ (sub_ne_zero.mpr n)
    rw [g,pressureForm_apply,map_sub (L-M),h,sub_self,map_zero,neg_zero] at p
    exact lt_irrefl _ p
  have onto : Function.Surjective (L-M) := by
    intro y
    obtain ⟨z,hz⟩ := u.solve e (-y)
    refine ⟨z,sub_eq_zero.mp ((pairing_perfect u.high i o one_pos).1 _ fun x => ?_)⟩
    have h := hz x
    rw [g,pressureForm_apply,map_neg,neg_inj] at h
    rw [map_sub,h,sub_self]
  exact ⟨ContinuousLinearEquiv.ofBijective (L-M) (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr onto),rfl⟩

theorem kernel_smooth (a : e.Rows L) {x : Pair} (hx : L x = 0) :
    ContDiff ℝ ∞ (synthesis 19 x.1) ∧ ContDiff ℝ ∞ (synthesis 19 x.2) := by
  obtain ⟨M,_,b⟩ := shifts i o (by norm_num : 4 ≤ 18)
  obtain ⟨u,g⟩ := e.shifted a b
  apply u.smooth e
  intro y
  rw [g,pressureForm_apply,sub_apply,hx,zero_sub,map_neg,neg_neg,
    pairing_eq,one_mul,(b x).1,(b x).2]

end Region

end ShapeAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
