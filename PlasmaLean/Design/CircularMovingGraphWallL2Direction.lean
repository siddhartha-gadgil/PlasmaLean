/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2TestPoly
public import PlasmaLean.Design.CircularMovingGraphWallL2Tail

/-! # Finite angular derivative tests without differentiating the height -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i j : CurvedFace} {X Y : Map3} {f g : Label}
variable {U V : Plane → Plane} {w r s : Label} {E : ℝ}

theorem row_cauchy (i : CurvedFace) (h : Square f) (c : Continuous g) :
    weightedRow i f g ^ 2 ≤ weightedRow i f f * weightedRow i g g := by
  have a : Continuous i.area := jac_cont i.toClockFace
  have l := (truncate_product i h a).inner (𝕜 := ℝ) (tendsto_const_nhds (x := (mem c 2).toLp g))
  have lim : Tendsto (fun S => weightedRow i (truncate i f S) g) atTop (𝓝 (weightedRow i f g)) := by
    simpa only [pairing,weightedRow,mul_comm (f _) (i.area _),
      mul_comm (truncate i f _ _) (i.area _)] using l
  exact le_of_tendsto_of_tendsto (lim.pow 2) ((row_tendsto i h).mul_const _)
    (Eventually.of_forall fun S => weightedRow_cauchy i (truncate_smooth i f S).continuous c)

theorem recover (h : Square f) (cu : Continuous U) (cv : Continuous V)
    (cr : ContDiff ℝ 1 r) (cs : ContDiff ℝ 1 s) (cw : ContDiff ℝ 1 w) {d : Plane}
    (inv : ∀ q, r q • U q + s q • V q = weight i q • d) :
    response U f (r*w) + response V f (s*w) =
      response (fun _ => d) (weighted i f) w + weightedRow i f (w * Load.rest i r s U V) := by
  have a : Continuous i.area := jac_cont i.toClockFace
  have e : Integrable (fun q => i.area q * f q * (w * Load.rest i r s U V) q) cellMeasure :=
    ((mem a ∞).mul (r := 2) h).integrable_mul
      (mem (cw.continuous.mul (Load.rest_cont i cr cs cu cv)) 2)
  rw [response,response,response,weightedRow,
    ← integral_add (test_int (w:=r*w) h cu (cr.mul cw)) (test_int (w:=s*w) h cv (cs.mul cw)),
    ← integral_add (test_int (weighted_square i h) (continuous_const (y:=d)) cw) e]
  apply integral_congr_ae
  filter_upwards with q
  have e' := congrArg (fderiv ℝ w q) (inv q)
  rw [map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at e'
  rw [fderiv_mul (cr.differentiable one_ne_zero q) (cw.differentiable one_ne_zero q),
    fderiv_mul (cs.differentiable one_ne_zero q) (cw.differentiable one_ne_zero q)]
  simp [Load.rest,weighted]
  have ne : i.area q ≠ 0 := (jac_positive i.toClockFace q).ne'
  field_simp
  linear_combination f q * e'

theorem direction (h : Square f) (cu : Continuous U) (cv : Continuous V)
    (inv : Inverse i U V) (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map))
    (en : 0 ≤ E) (x : Tests i j U f E) (y : Tests i j V f E) (d : Plane) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ),
      response (fun _ => d) (weighted i f) (Complex.reCLM ∘ facePoly S a) ^ 2 ≤
        C * modeMass S a := by
  obtain ⟨r,s,cr,pr,cs,ps,eq⟩ := inv d
  obtain ⟨A,pa,one⟩ := x.poly off cu h en cr pr
  obtain ⟨B,pb,two⟩ := y.poly off cv h en cs ps
  have cb := Load.rest_cont i cr cs cu cv
  obtain ⟨C,pc,three⟩ := fourier_mass i cb
  have pos := weightedRow_nonneg i f
  refine ⟨3*(A+B+weightedRow i f f*C),by positivity,?_⟩
  intro S a
  let w := Complex.reCLM ∘ facePoly S a
  have cw : ContDiff ℝ 1 w := facePoly_real_smooth S a
  have z := (row_cauchy i h (cw.continuous.mul cb)).trans
    (mul_le_mul_of_nonneg_left (three S a Complex.reCLM (Complex.reCLM.opNorm_le_bound
      zero_le_one fun z => by simpa using Complex.abs_re_le_norm z)) pos)
  have rel := recover h cu cv cr cs cw eq
  rw [eq_sub_of_add_eq rel.symm]
  have t (a b c : ℝ) : (a+b-c)^2 ≤ 3 * (a^2+b^2+c^2) := by
    nlinarith only [sq_nonneg (a-b),sq_nonneg (a+c),sq_nonneg (b+c)]
  apply (t _ _ _).trans
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (one S a) (two S a)) z)
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
