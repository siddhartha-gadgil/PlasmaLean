/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditMollify
public import PlasmaLean.Design.CircularMovingGraphWallCoilMinimum

/-! # Estimates for pulled tangential densities with a single continuous derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

namespace WallL2

open scoped Classical

structure SmallLabel (r : Plane → ℝ) (M : ℝ) : Prop where
  smooth : ContDiff ℝ 1 r
  per : Periodic r
  small : ∀ q ∈ angularCell, ‖r q‖ ≤ M ∧ ‖fderiv ℝ r q‖ ≤ M

variable {i : CurvedFace} {D : Set Space}

def SmallTangential (i : CurvedFace) (W : Plane → Space) (M : ℝ) : Prop :=
  ∃ r : Fin 3 → Plane → ℝ, (∀ k, SmallLabel (r k) M) ∧
    ∀ q, W q = (i.area q ^ 2 * i.speed q) •
      (r 0 q • cross (i.N q) (coordVec 0) + r 1 q • cross (i.N q) (coordVec 1) +
        r 2 q • cross (i.N q) (coordVec 2))

theorem component (h : i.LoadStokes D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Space → Space), ClosedTest (closure D) A →
      Continuous (A ∘ i.toTestFace.map) →
      ∀ (f r : Plane → ℝ) (M : ℝ), ContDiff ℝ 1 f → Periodic f → SmallLabel r M →
      ∀ e : Space, ‖e‖ = 1 →
        i.componentPair f r e A ^ 2 ≤ C*M^2*i.loadHalf f * ∫ x in D, ‖A x‖^2 := by
  obtain ⟨C,hC,est⟩ := h.component
  refine ⟨C,hC,?_⟩
  intro A test ca f r M cf pf small e he
  let δ := fun n : ℕ => 1 / ((n:ℝ) + 1)
  have lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u smooth per close using
    fun n : ℕ => approximate small.smooth small.per (δ n) (by unfold δ; positivity)
  have more {E : Type} [NormedAddCommGroup E] (x y : E) : ‖x‖ ≤ ‖y‖ + ‖x-y‖ := by
    simpa using norm_add_le y (x-y)
  have bd (n : ℕ) : CurvedFace.SmallLabel (u n) (M+δ n) := by
    refine ⟨(smooth n).of_le (by norm_num),per n,?_⟩
    intro q hq
    have b := small.small q hq
    constructor
    · exact (more (u n q) (r q)).trans (add_le_add b.1
        (by rw [norm_sub_rev]; exact (close n q).1))
    · exact (more _ _).trans (add_le_add b.2
        (by rw [norm_sub_rev]; exact (close n q).2))
  let Y := fun q => i.area q * f q * i.speed q *
    (i.area q * ⟪cross (i.N q) e,A (i.toTestFace.map q)⟫)
  have a : Continuous i.area := jac_cont i.toClockFace
  have cY : Continuous Y := ((a.mul cf.continuous).mul i.an.continuous).mul
    (a.mul (((crossBilinear.continuous.comp i.cn).clm_apply continuous_const).inner ca))
  have eq (g : Label) (cg : Continuous g) : i.componentPair f g e A =
      ∫ q, Y q * g q ∂cellMeasure := by
    unfold componentPair
    erw [cell_eq (((a.mul cf.continuous).mul i.an.continuous).mul
      ((a.mul cg).mul (((crossBilinear.continuous.comp i.cn).clm_apply
        (continuous_const (y := e))).inner ca)))]
    apply integral_congr_ae
    filter_upwards with q
    simp only [Y,Pi.mul_apply,Function.comp_apply,crossBilinear_apply]
    ring
  have l : Tendsto (fun n => i.componentPair f (u n) e A) atTop
      (𝓝 (i.componentPair f r e A)) := by
    simp_rw [fun n => eq (u n) (smooth n).continuous,eq r small.smooth.continuous]
    refine tendsto_integral_of_dominated_convergence
      (fun q => ‖Y q‖ * (‖r q‖ + 1))
      (fun n => (cY.mul (smooth n).continuous).aestronglyMeasurable)
      (cell_integrable (cY.norm.mul (small.smooth.continuous.norm.add continuous_const))) ?_ ?_
    · intro n
      filter_upwards with q
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have d : δ n ≤ 1 := (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)
      refine (more _ (r q)).trans (add_le_add le_rfl ?_)
      rw [norm_sub_rev]
      exact (close n q).1.trans d
    filter_upwards with q
    apply tendsto_const_nhds.mul
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
      rw [norm_sub_rev]; exact (close n q).1) lim
  have k := (((tendsto_const_nhds (x := C)).mul
    (((tendsto_const_nhds (x := M)).add lim).pow 2)).mul
    (tendsto_const_nhds (x := i.loadHalf f))).mul
    (tendsto_const_nhds (x := ∫ x in D, ‖A x‖^2))
  rw [add_zero] at k
  exact le_of_tendsto_of_tendsto (l.pow 2) k
    (Eventually.of_forall fun n => est A test ca f (u n) _ cf pf (bd n) e he)

theorem SmallTangential.cont {V : Plane → Space} {M : ℝ} (h : SmallTangential i V M) :
    Continuous V := by
  obtain ⟨r,c,e⟩ := h
  have a : Continuous i.area := jac_cont i.toClockFace
  have b (k : Fin 3) : Continuous (fun q => r k q • cross (i.N q) (coordVec k)) :=
    (c k).smooth.continuous.smul
      ((crossBilinear.continuous.comp i.cn).clm_apply continuous_const)
  rw [funext e]
  exact ((a.pow 2).mul i.an.continuous).smul (((b 0).add (b 1)).add (b 2))

private theorem work_components {V : Plane → Space} {f : Plane → ℝ} {A : Space → Space}
    {r : Fin 3 → Plane → ℝ} (c : ∀ k, Continuous (r k)) (cf : Continuous f)
    (ca : Continuous (A ∘ i.toTestFace.map))
    (h : ∀ q, V q = (i.area q^2 * i.speed q) •
      (r 0 q • cross (i.N q) (coordVec 0) + r 1 q • cross (i.N q) (coordVec 1) +
        r 2 q • cross (i.N q) (coordVec 2))) :
    i.loadWork f V A = i.componentPair f (r 0) (coordVec 0) A +
      i.componentPair f (r 1) (coordVec 1) A + i.componentPair f (r 2) (coordVec 2) A := by
  let G := fun (k : Fin 3) (q : Plane) => i.area q * f q * i.speed q *
    (i.area q * r k q * ⟪cross (i.N q) (coordVec k),A (i.toTestFace.map q)⟫)
  have a : Continuous i.area := jac_cont i.toClockFace
  have b (k) : Continuous (G k) := ((a.mul cf).mul i.an.continuous).mul
    ((a.mul (c k)).mul
      (((crossBilinear.continuous.comp i.cn).clm_apply continuous_const).inner ca))
  unfold loadWork componentPair
  erw [cell_eq (b 0),cell_eq (b 1),cell_eq (b 2),
    ← integral_add (cell_integrable (b 0)) (cell_integrable (b 1)),
    ← integral_add ((cell_integrable (b 0)).add (cell_integrable (b 1))) (cell_integrable (b 2))]
  apply integral_congr_ae
  filter_upwards with q
  simp only [h,real_inner_smul_left,inner_add_left,G,Pi.add_apply]
  ring

theorem work (h : i.LoadStokes D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : Space → Space}, ClosedTest (closure D) A →
      Continuous (A ∘ i.toTestFace.map) →
      ∀ {f : Plane → ℝ} {V : Plane → Space} {M : ℝ},
        ContDiff ℝ 1 f → Periodic f → SmallTangential i V M →
        i.loadWork f V A ^ 2 ≤ C*M^2*i.loadHalf f * ∫ x in D, ‖A x‖^2 := by
  obtain ⟨C,p,g⟩ := component h
  refine ⟨9*C,by positivity,?_⟩
  rintro A test ca f V M cf pf ⟨r,c,h⟩
  rw [work_components (fun k => (c k).smooth.continuous) cf.continuous ca h]
  have q (k) := g A test ca f (r k) M cf pf (c k) (coordVec k) (by simp [coordVec])
  let d := fun k => i.componentPair f (r k) (coordVec k) A
  nlinarith only [q 0,q 1,q 2,sq_nonneg (d 0-d 1),sq_nonneg (d 0-d 2),sq_nonneg (d 1-d 2)]

theorem SmallTangential.mono {V : Plane → Space} {M N : ℝ} (h : SmallTangential i V M)
    (le : M ≤ N) : SmallTangential i V N := by
  obtain ⟨r,s,h⟩ := h
  refine ⟨r,fun k => ⟨(s k).smooth,(s k).per,?_⟩,h⟩
  intro q hq
  exact ⟨((s k).small q hq).1.trans le,((s k).small q hq).2.trans le⟩

end WallL2

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
