/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPaired

/-! # Two-point angular transfer with unequal rates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped RealInnerProductSpace ContDiff

variable {W : Y × Y → ℝ} {R ν U : Y → ℝ} (η : ℝ) (i : Fin 3)

theorem paired_rate (v : ContDiff ℝ ∞ ν) (a : SpinFree ν) (u : ContDiff ℝ ∞ U)
    (x : Y × Y) :
    pairedRotation i (increment η (fun y => ν y * U y)) x =
      (ν x.2 * rotation i U x.2 - ν x.1 * rotation i U x.1) / η := by
  have j (y) : rotation i (fun y => ν y * U y) y = ν y * rotation i U y := by
    have z := a.zero (v.of_le (by simp)) i y
    unfold rotation at *
    erw [fderiv_mul (v.differentiable (by simp) y) (u.differentiable (by simp) y)]
    simp [z]
  rw [paired_increment i η ((v.mul u).differentiable (by simp)),j,j]

def pairedTerm (η : ℝ) (i : Fin 3) (W : Y × Y → ℝ) (R ν U : Y → ℝ) (x : Y × Y) :=
  let d := increment η U
  let D := pairedRotation i d x
  ν x.1 * phi (R x.1) (d x) * pairedRotation i (pairedRotation i W) x -
    W x * ν x.1 * curvature (R x.1) (d x) * D^2 -
    (ν x.2 - ν x.1) / η * ((pairedRotation i W x * n (R x.1) (d x) +
      W x * curvature (R x.1) (d x) * D) * rotation i U x.2)

variable (c : ContDiff ℝ ∞ W) (k : HasCompactSupport W)
    (r : ContDiff ℝ ∞ R) (p : ∀ y, 0 < R y) (q : SpinFree R)
    (v : ContDiff ℝ ∞ ν) (a : SpinFree ν) (u : ContDiff ℝ ∞ U)
include c k r p q v a u

theorem paired_axis :
    Integrable (fun x => W x * n (R x.1) (increment η U x) *
      ((ν x.2 * rotation i (rotation i U) x.2 - ν x.1 * rotation i (rotation i U) x.1)/η)) ∧
    Integrable (pairedTerm η i W R ν U) ∧
    (∫ x, W x * n (R x.1) (increment η U x) *
      ((ν x.2 * rotation i (rotation i U) x.2 - ν x.1 * rotation i (rotation i U) x.1)/η)) =
      ∫ x, pairedTerm η i W R ν U x := by
  let d := increment η U
  let N := fun x : Y × Y => n (R x.1) (d x)
  let A := fun x : Y × Y => phi (R x.1) (d x)
  let M := fun x : Y × Y => ν x.1 * A x
  let G := increment η (fun y => ν y * rotation i U y)
  have cd : ContDiff ℝ ∞ d := increment_smooth η u
  have cn : ContDiff ℝ ∞ N := paired_radial_smooth r cd p n_smooth
  have ca : ContDiff ℝ ∞ A := paired_radial_smooth r cd p phi_smooth
  have cm : ContDiff ℝ ∞ M := (v.comp contDiff_fst).mul ca
  have cg : ContDiff ℝ ∞ G := increment_smooth η (v.mul (rotation_smooth u i))
  have cw := pairedRotation_smooth c i
  have sk : HasCompactSupport (pairedRotation i W) := directional_compact k _
  obtain ⟨l,j,h⟩ := paired_parts i ((c.mul cn).of_le (by simp)) (cg.of_le (by simp)) (Or.inl k.mul_right)
  obtain ⟨b,t,f⟩ := paired_parts i (cm.of_le (by simp)) (cw.of_le (by simp)) (Or.inr sk)
  have e : (fun x => G x * pairedRotation i (fun y => W y * N y) x) =
      fun x => pairedRotation i W x * pairedRotation i M x +
        M x * pairedRotation i (pairedRotation i W) x - pairedTerm η i W R ν U x := by
    funext x
    have pn : pairedRotation i N x =
        curvature (R x.1) (d x) * pairedRotation i d x :=
      paired_radial i r q (cd.differentiable (by simp)) x (n_smooth (p _) _) (n_d (p _) _)
    have pa : pairedRotation i A x = N x * pairedRotation i d x :=
      paired_radial i r q (cd.differentiable (by simp)) x (phi_smooth (p _) _) (phi_d (p _) _)
    have pm : pairedRotation i M x = ν x.1 * (N x * pairedRotation i d x) := by
      unfold M
      erw [paired_mul i ((v.comp contDiff_fst).differentiable (by simp))
        (ca.differentiable (by simp)),paired_fst i (v.differentiable (by simp)),a.zero
        (v.of_le (by simp)),pa,zero_mul,zero_add]
      rfl
    rw [paired_mul i (c.differentiable (by simp)) (cn.differentiable (by simp)),pn,pm]
    simp only [pairedTerm,N,M,A,d,G,paired_increment i η (u.differentiable (by simp))]
    simp only [increment]
    ring
  simp_rw [show pairedRotation i G = _ from funext (paired_rate η i v a (rotation_smooth u i))] at l h
  have w : (fun x => pairedTerm η i W R ν U x) = fun x =>
      pairedRotation i W x * pairedRotation i M x +
        M x * pairedRotation i (pairedRotation i W) x -
        G x * pairedRotation i (fun y => W y * N y) x := by
    funext x
    have ex := congrFun e x
    rw [ex]
    ring
  refine ⟨l,?_,?_⟩
  · change Integrable (fun x => pairedTerm η i W R ν U x)
    rw [w]
    exact (t.add b).sub j
  rw [w]
  erw [integral_sub (t.add b) j,integral_add t b,f,h]
  ring

/-- The complete angular contribution to the difference entropy. -/
def pairedCost (η : ℝ) (W : Y × Y → ℝ) (R ν U : Y → ℝ) (x : Y × Y) :=
  let d := increment η U
  ν x.1 * phi (R x.1) (d x) * pairedAngular W x -
    W x * ν x.1 * curvature (R x.1) (d x) * (∑ j, pairedRotation j d x ^ 2) -
    (ν x.2 - ν x.1) / η * (∑ j, (pairedRotation j W x * n (R x.1) (d x) +
      W x * curvature (R x.1) (d x) * pairedRotation j d x) * rotation j U x.2)

theorem paired_identity :
    Integrable (fun x => W x * n (R x.1) (increment η U x) *
      ((ν x.2 * angular U x.2 - ν x.1 * angular U x.1)/η)) ∧
    Integrable (pairedCost η W R ν U) ∧
    (∫ x, W x * n (R x.1) (increment η U x) *
      ((ν x.2 * angular U x.2 - ν x.1 * angular U x.1)/η)) =
      ∫ x, pairedCost η W R ν U x := by
  let f := fun j (x : Y × Y) => W x * n (R x.1) (increment η U x) *
      ((ν x.2 * rotation j (rotation j U) x.2 - ν x.1 * rotation j (rotation j U) x.1)/η)
  let g := fun j => pairedTerm η j W R ν U
  have j := fun j => paired_axis η j c k r p q v a u
  have b : ∀ j ∈ Finset.univ, Integrable (f j) := fun i _ => (j i).1
  have h : ∀ j ∈ Finset.univ, Integrable (g j) := fun i _ => (j i).2.1
  have l (x : Y × Y) : W x * n (R x.1) (increment η U x) *
      ((ν x.2 * angular U x.2 - ν x.1 * angular U x.1)/η) = ∑ i, f i x := by
    simp only [angular,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div,f]
  have t : pairedCost η W R ν U = fun x => ∑ i, g i x := by
    funext x
    simp only [pairedCost,pairedAngular,Finset.mul_sum,← Finset.sum_sub_distrib,g,pairedTerm]
  rw [t]
  simp_rw [l]
  refine ⟨integrable_finsetSum _ b,integrable_finsetSum _ h,?_⟩
  rw [integral_finsetSum _ b,integral_finsetSum _ h]
  exact Finset.sum_congr rfl fun i _ => (j i).2.2

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
