/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewReferenceGapCombined
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditTruncation
public import PlasmaLean.Design.CircularMovingGraphWallFiniteReducedFourth

/-! # Half-order control of the weighted heights in the wall energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.ReferenceGap

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open Fields.QSRank WallL2
open scoped RealInnerProductSpace ContDiff

open WallPath.Nonlinear

variable {i : CurvedFace} {f g : Label} {l : ℝ}

/-- Fourier coefficients only see the measured label cell. -/
private theorem same_coeff (cf : Continuous f) (cg : Continuous g) (eq : f =ᵐ[cellMeasure] g) :
    loadCoeff f = loadCoeff g := by
  funext k
  have p : (2*(π:ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_pos.ne')
  apply mul_left_cancel₀ (pow_ne_zero 2 p)
  rw [← coeff_integral (WallL2.mem cf 2) k,← coeff_integral (WallL2.mem cg 2) k]
  exact integral_congr_ae (eq.mono fun q e => by dsimp only; rw [e])

/-- Multiplication by the smooth, fixed area-speed weight is bounded
on the half-order norm. A continuous lift only needs to be bounded on
the cell, since clipping outside the cell preserves every coefficient. -/
theorem load_weight (i : CurvedFace) :
    ∃ K > (0:ℝ), ∀ {f : Label} {M : ℝ}, Continuous f →
      HalfAudit.Estimate f M → i.loadHalf f ≤ K*M := by
  obtain ⟨v,ev,_,cv,_⟩ := Reduced.density i
  let A := 4 * FiniteLift.size 1 v ^ 2
  refine ⟨A + 1,by unfold A; positivity,?_⟩
  intro f M cf h
  obtain ⟨B,pb,b⟩ := WallL2.bounded cf
  let w : Label := fun q => max (-B) (min B (f q))
  have cw : Continuous w := continuous_const.max (continuous_const.min cf)
  have bd (q) : ‖w q‖ ≤ B := by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have eq : w =ᵐ[cellMeasure] f := by
    filter_upwards [b] with q hq
    rw [Real.norm_eq_abs,abs_le] at hq
    exact (congrArg (max (-B)) (min_eq_right hq.2)).trans (max_eq_right hq.1)
  have prod : loadCoeff (weighted i f) = loadCoeff (v*w) := by
    refine same_coeff (cf.mul (WallL2.weight_smooth i).continuous) (cv.continuous.mul cw) ?_
    filter_upwards [eq] with q e
    change f q * (i.area q * i.speed q) = v q * w q
    rw [e,ev,mul_comm]
  have nonneg := (show 0 ≤ halfCost (loadCoeff f) from
    tsum_nonneg fun _ =>
      mul_nonneg (zero_le_one.trans (halfWeight_one _)) (sq_nonneg _)).trans h.bound
  have finite (S : Finset FaceMode) : modeMass S (loadCoeff w) ≤ 2*M := by
    rw [same_coeff cw cf eq]
    have u := (h.summable.sum_le_tsum S
      (fun k _ => mul_nonneg (zero_le_one.trans (halfWeight_one k)) (sq_nonneg _))).trans h.bound
    refine le_trans ?_ (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ =>
      (mul_le_mul_of_nonneg_right (WallLinear.Audit.radius_le k) (sq_nonneg _)).trans_eq
        (mul_assoc _ _ _)
  rw [WallL2.cost,prod]
  have step (S : Finset FaceMode) : HalfAudit.cost S (loadCoeff (v*w)) ≤ A*M := by
    have t := Reduced.multiplier S cv cw bd (by positivity : 0 ≤ 2*M) finite
    refine le_trans ?_ (t.trans_eq (show _ = A*M by unfold A; ring))
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (WallL2.weight_bound k) (sq_nonneg _)
  exact (HalfAudit.total step).2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    zero_le_one) nonneg)

/-- A constant chosen before the adjacent volumes and the heights.
Both adjacent energies and the surface square are charged against the
same budget. Only the open set avoiding the other face is fixed. -/
theorem weighted_estimate {N : Set Space} (pl : 0 < l) (op : IsOpen N)
    (sub : range (chart i) ⊆ N) :
    ∃ H > (0:ℝ), ∀ {U V : Set Space} {P Q : Space → Space} {f : Label} {E : ℝ},
      Continuous f → HalfAudit.Balance i N U f (left i l) P (-1) →
      HalfAudit.Balance i N V f (right i l) Q 1 →
      bulk U P + bulk V Q ≤ 3*E → row i f ≤ E → i.loadHalf f ≤ H*E := by
  obtain ⟨B,U,V,b,pu,pv⟩ := scaled i pl
  obtain ⟨K,k,_,c⟩ := HalfAudit.surface i B
  obtain ⟨C,_,_,d⟩ := c N op sub
  obtain ⟨J,j,cost⟩ := load_weight i
  refine ⟨J*(K*C^2*3+K),by positivity,?_⟩
  intro A D P Q f E cf x y e r
  have bnd := d A D P Q _ _ U V f b (WallL2.mem cf 2)
    (i.ax.continuous.const_smul l) (i.ay.continuous.const_smul l) pu pv x y
  exact (cost cf bnd).trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left e (show 0 ≤ K*C^2 by positivity))
    (mul_le_mul_of_nonneg_left r k.le)) j.le).trans_eq (by ring))

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.ReferenceGap
