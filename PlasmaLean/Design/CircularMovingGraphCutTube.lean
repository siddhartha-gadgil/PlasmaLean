/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutScale

/-! # A common exceptional set for both pressure sheets -/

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
namespace Cuts


open Metric GraphMetric.Dilation

variable {A O B D bad : Set Space} {L R M : ℝ} {x y : Space}

/-- A single time-independent exceptional set for both pressure faces.
Closed thickenings permit a non-strict speed or diameter bound. -/
structure Tube (A O B : Set Space) (R M L : ℝ) (bad : Set Space) : Prop where
  measurable : MeasurableSet bad
  finite : volume bad ≠ ⊤
  size : volume.real bad ≤ M*L^2
  inner : cthickening R (frontier (Dilation.back L ⁻¹' A)) ⊆ bad
  outer : cthickening R (frontier (Dilation.back L ⁻¹' O)) ⊆ bad
  separated : Disjoint bad (Dilation.back L ⁻¹' B)

private theorem no_cross (hx : x ∉ cthickening R (frontier D))
    (d : dist x y ≤ R) (m : x ∈ D) : y ∈ D := by
  by_contra z
  have ne : D ≠ univ := fun h => z (h.symm ▸ mem_univ y)
  obtain ⟨a,ha,e⟩ := exists_mem_frontier_infDist_compl_eq_dist m ne
  exact hx (mem_cthickening_of_dist_le _ a _ _ ha
    (e.symm.le.trans ((infDist_le_dist_of_mem (show y ∈ Dᶜ from z)).trans d)))

theorem side (hx : x ∉ cthickening R (frontier D)) (d : dist x y ≤ R) :
    y ∈ D ↔ x ∈ D := by
  refine ⟨fun h => by_contra (fun m => ?_),no_cross hx d⟩
  have s : x ∉ cthickening R (frontier Dᶜ) := by rwa [frontier_compl]
  exact no_cross s d (show x ∈ Dᶜ from m) h

theorem Tube.same (h : Tube A O B R M L bad) (hx : x ∉ bad) (d : dist x y ≤ R) :
    (Dilation.back L y ∈ A ↔ Dilation.back L x ∈ A) ∧
    (Dilation.back L y ∈ O ↔ Dilation.back L x ∈ O) :=
  ⟨side (D := Dilation.back L ⁻¹' A) (mt (@h.inner x) hx) d,side (D := Dilation.back L ⁻¹' O) (mt (@h.outer x) hx) d⟩

theorem Tube.protected (h : Tube A O B R M L bad) (ba : B ⊆ A)
    (hx : Dilation.back L x ∈ B) :
    closedBall x R ⊆ Dilation.back L ⁻¹' A := by
  have out : x ∉ bad := fun m => disjoint_left.mp h.separated m hx
  intro y hy
  exact (h.same out (dist_comm y x ▸ mem_closedBall.mp hy : dist x y ≤ R)).1.mpr (ba hx)

theorem Tube.regions (h : Tube A O B R M L bad) (hx : x ∉ bad) :
    closedBall x R ⊆ Dilation.back L ⁻¹' A ∨
    closedBall x R ⊆ Dilation.back L ⁻¹' (O \ A) ∨
    closedBall x R ⊆ Dilation.back L ⁻¹' Oᶜ := by
  have e (y) (hy : y ∈ closedBall x R) := h.same hx
    (show dist x y ≤ R by rw [dist_comm]; exact mem_closedBall.mp hy)
  by_cases z : Dilation.back L x ∈ A
  · exact Or.inl (fun _ hy => (e _ hy).1.mpr z)
  by_cases m : Dilation.back L x ∈ O
  · exact Or.inr (Or.inl fun _ hy => ⟨(e _ hy).2.mpr m,mt (e _ hy).1.mp z⟩)
  exact Or.inr (Or.inr fun _ hy => mt (e _ hy).2.mp m)


private theorem one_tube (a : Regular A) (b : IsCompact (closure B)) (ba : closure B ⊆ A)
    (pr : 0 < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ L : ℝ in atTop,
      let S := thickening (2*R) (frontier (Dilation.back L ⁻¹' A))
      volume S ≠ ⊤ ∧ volume.real S ≤ K*L^2 ∧ Disjoint S (Dilation.back L ⁻¹' B) := by
  obtain ⟨C,pc,z⟩ := a.layer
  obtain ⟨δ,pδ,clear⟩ := b.exists_cthickening_subset_open a.op ba
  rw [cthickening_closure] at clear
  refine ⟨C*(2*R),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*R),eventually_ge_atTop (2*R/δ)] with L hl hδ
  have pl : 0 < L := by linarith
  have pt : 0 < 2*R/L := by positivity
  have le : 2*R/L ≤ δ := by
    rw [div_le_iff₀ pl,mul_comm δ L]
    exact (div_le_iff₀ pδ).mp hδ
  have eq := thickening_scale pl (frontier A) (2*R/L)
  rw [mul_div_cancel₀ _ pl.ne'] at eq
  dsimp only
  rw [frontier_scale pl,eq]
  have bound := z _ ⟨pt,(div_le_one pl).mpr hl⟩
  have finite := (a.bd.closure.subset frontier_subset_closure).thickening (δ := 2*R/L)
  have sc := (finite.isCompact_closure.image
    (by fun_prop : Continuous (fun x : Space => L • x))).isBounded.subset (image_mono subset_closure)
  rw [scaled_region pl] at sc
  refine ⟨sc.measure_lt_top.ne,?_,?_⟩
  · have lt := ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
    rw [ENNReal.toReal_ofReal (mul_pos pc pt).le] at lt
    rw [volume_scale pl isOpen_thickening.measurableSet]
    refine (mul_le_mul_of_nonneg_left lt (pow_nonneg pl.le 3)).trans_eq ?_
    field_simp
  rw [disjoint_left]
  intro x hx xb
  obtain ⟨y,hy,h⟩ := mem_thickening_iff.mp hx
  have hy' : y ∈ A :=
    clear (mem_cthickening_of_dist_le _ (Dilation.back L x) _ _ xb
      (by rw [dist_comm]; exact h.le.trans le))
  rw [a.op.frontier_eq] at hy
  exact hy.2 hy'

/-- The constant works for every sufficiently large spatial scale and for
both sheets simultaneously. The choice of B is independent of the scale. -/
theorem common_tube (a : Regular A) (o : Regular O) (b : Regular B)
    (ba : closure B ⊆ A) (ao : A ⊆ O) (pr : 0 < R) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ L : ℝ in atTop, ∃ bad, Tube A O B R M L bad := by
  obtain ⟨X,px,u⟩ := one_tube a b.bd.isCompact_closure ba pr
  obtain ⟨Y,py,v⟩ := one_tube o b.bd.isCompact_closure (ba.trans ao) pr
  refine ⟨X+Y,by positivity,?_⟩
  filter_upwards [u,v] with L h j
  refine ⟨thickening (2*R) (frontier (Dilation.back L ⁻¹' A)) ∪
    thickening (2*R) (frontier (Dilation.back L ⁻¹' O)),
    (isOpen_thickening.union isOpen_thickening).measurableSet,?_,?_,?_,?_,?_⟩
  · exact measure_union_ne_top h.1 j.1
  · rw [add_mul]
    exact (measureReal_union_le _ _).trans (add_le_add h.2.1 j.2.1)
  · exact (cthickening_subset_thickening' (by positivity) (by linarith : R < 2*R) _).trans
      subset_union_left
  · exact (cthickening_subset_thickening' (by positivity) (by linarith : R < 2*R) _).trans
      subset_union_right
  exact disjoint_union_left.mpr ⟨h.2.2,j.2.2⟩

/-- A cube containing a good point can be tested together with every
trajectory ending in the cube, using a single combined travel bound. -/
theorem Tube.cube (h : Tube A O B R M L bad) (hx : x ∉ bad)
    {Q : Set Space} (xq : x ∈ Q) {d r : ℝ} (diam : ∀ z ∈ Q, ∀ w ∈ Q, dist z w ≤ d)
    (room : d+r ≤ R) {z : Space} (zq : z ∈ Q) (travel : dist z y ≤ r) :
    (Dilation.back L y ∈ A ↔ Dilation.back L x ∈ A) ∧
    (Dilation.back L y ∈ O ↔ Dilation.back L x ∈ O) :=
  h.same hx ((dist_triangle x z y).trans ((add_le_add (diam x xq z zq) travel).trans room))

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
