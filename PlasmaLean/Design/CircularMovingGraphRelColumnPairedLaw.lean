/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedTime
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedIdentity

/-! # Spatial form of the fixed-width paired entropy balance -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped RealInnerProductSpace ContDiff
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction Planar

def spinCost (η : ℝ) (W : Y × Y → ℝ) (R U : Y → ℝ) (C : Fin 3 → Y → ℝ)
    (x : Y × Y) :=
  ∑ j, increment η (C j) x *
    (pairedRotation j W x * n (R x.1) (increment η U x) +
     W x * curvature (R x.1) (increment η U x) * pairedRotation j (increment η U) x)

variable {W : Y × Y → ℝ} {R ν U : Y → ℝ} {C : Fin 3 → Y → ℝ}
    (η : ℝ) (c : ContDiff ℝ ∞ W) (k : HasCompactSupport W)
    (r : ContDiff ℝ ∞ R) (p : ∀ y, 0 < R y) (q : SpinFree R)
    (u : ContDiff ℝ ∞ U) (g : ∀ j, ContDiff ℝ ∞ (C j))
include c k r p q u g

theorem spin_transfer :
    let L := fun x => W x * n (R x.1) (increment η U x) *
      increment η (fun y => ∑ j, rotation j (C j) y) x
    Integrable L ∧ Integrable (spinCost η W R U C) ∧
      (∫ x, L x) = -(∫ x, spinCost η W R U C x) := by
  intro L
  let N := fun x : Y × Y => n (R x.1) (increment η U x)
  let F := fun j x => W x * N x * pairedRotation j (increment η (C j)) x
  let G := fun j x => increment η (C j) x * pairedRotation j (fun y => W y * N y) x
  have d := increment_smooth η u
  have b : ContDiff ℝ ∞ N := paired_radial_smooth r d p n_smooth
  have a := fun j => paired_parts j ((c.mul b).of_le (by simp))
    ((increment_smooth η (g j)).of_le (by simp)) (Or.inl k.mul_right)
  have i : ∀ j ∈ Finset.univ, Integrable (F j) := fun j _ => (a j).1
  have z : ∀ j ∈ Finset.univ, Integrable (G j) := fun j _ => (a j).2.1
  have l : L = fun x => ∑ j, F j x := by
    funext x
    have h (j) := paired_increment j η ((g j).differentiable (by simp)) x
    simp only [L,F,h,increment,N,← Finset.sum_sub_distrib,Finset.sum_div,Finset.mul_sum]
  have t : spinCost η W R U C = fun x => ∑ j, G j x := by
    funext x
    apply Finset.sum_congr rfl
    intro j _
    have dn : pairedRotation j N x =
        curvature (R x.1) (increment η U x) * pairedRotation j (increment η U) x :=
      paired_radial j r q (d.differentiable (by simp)) x (n_smooth (p _) _) (n_d (p _) _)
    unfold G
    rw [paired_mul j (c.differentiable (by simp)) (b.differentiable (by simp)),dn]
    simp only [N,mul_assoc]
  rw [l,t]
  refine ⟨integrable_finsetSum _ i,integrable_finsetSum _ z,?_⟩
  rw [integral_finsetSum _ i,integral_finsetSum _ z,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => (a j).2.2

/-- The drift and angular derivatives have been moved off the difference
of the two activities, including the angular convolution error. -/
def pairedSpace (η : ℝ) (W W' : Y × Y → ℝ) (R ν U : Y → ℝ)
    (V : Y → Y) (Q E : Y → ℝ) (C : Fin 3 → Y → ℝ) (x : Y × Y) :=
  let d := increment η U x
  (W' x + fderiv ℝ W x (pairedDrift V x)) * phi (R x.1) d -
    W x * (m (R x.1) d / R x.1^2) * fderiv ℝ R x.1 (V x.1) +
    pairedCost η W R ν U x +
    W x * n (R x.1) d * (increment η Q x + increment η E x) -
    spinCost η W R U C x

theorem transfer_balance {V : Y → Y} {M : ℝ} {Q E J : Y → ℝ} {W' : Y × Y → ℝ}
    (v : ContDiff ℝ ∞ ν) (a : SpinFree ν)
    (z : ZeroDiv V) (mv : Measurable V) (bv : ∀ y, ‖V y‖ ≤ M)
    (eq : ∀ y, J y = ν y * angular U y - fderiv ℝ U y (V y) + Q y + E y +
      ∑ j, rotation j (C j) y)
    (it : Integrable (fun x => W' x * phi (R x.1) (increment η U x) +
      W x * n (R x.1) (increment η U x) * increment η J x)) :
    Integrable (pairedSpace η W W' R ν U V Q E C) ∧
    (∫ x, W' x * phi (R x.1) (increment η U x) +
      W x * n (R x.1) (increment η U x) * increment η J x) =
      ∫ x, pairedSpace η W W' R ν U V Q E C x := by
  obtain ⟨li,di,hi,l⟩ := paired_transport η c k r p u z mv bv
  obtain ⟨ai,bi,h⟩ := paired_identity η c k r p q v a u
  obtain ⟨si,ti,t⟩ := spin_transfer η c k r p q u g
  let A := fun x => W x * n (R x.1) (increment η U x)
  let F := fun x => W' x * phi (R x.1) (increment η U x) + A x * increment η J x
  let L := fun x => A x * ((fderiv ℝ U x.2 (V x.2) - fderiv ℝ U x.1 (V x.1))/η)
  let D := fun x => fderiv ℝ W x (pairedDrift V x) * phi (R x.1) (increment η U x)
  let H := fun x : Y × Y => W x * (m (R x.1) (increment η U x) / R x.1^2) *
    fderiv ℝ R x.1 (V x.1)
  let B := fun x => A x * ((ν x.2 * angular U x.2 - ν x.1 * angular U x.1)/η)
  let S := fun x => A x * increment η (fun y => ∑ j, rotation j (C j) y) x
  have w : pairedSpace η W W' R ν U V Q E C =
      F + ((L + D) - H) + (pairedCost η W R ν U - B) - (S + spinCost η W R U C) := by
    funext x
    simp only [pairedSpace,Pi.add_apply,Pi.sub_apply,A,F,L,D,H,B,S,increment,eq]
    ring
  rw [w]
  have j := (li.add di).sub hi
  have y := bi.sub ai
  refine ⟨((it.add j).add y).sub (si.add ti),?_⟩
  simp only [Pi.sub_apply,Pi.add_apply]
  erw [integral_sub ((it.add j).add y) (si.add ti),integral_add (it.add j) y,
    integral_add it j,integral_sub (li.add di) hi,integral_add li di,
    integral_sub bi ai,integral_add si ti,l,h,t]
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
