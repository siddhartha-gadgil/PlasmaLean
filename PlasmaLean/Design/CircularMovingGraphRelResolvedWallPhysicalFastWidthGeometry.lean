/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthRealize
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBalancedTen

/-! # Uniform relative radii for a single balanced correction family -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

/-- The geometric choices are made on the reference device. One relative
radius bound works simultaneously for all positive physical widths. -/
structure Geometry (J : Gaps u) (W : Set Space) (M : ℝ) (D : ℝ → Ray.MatrixField)
    (δ : ℝ) : Prop where
  scale : 0 < δ
  positive : 0 < M
  correction : ∀ r ∈ Ioc (0:ℝ) δ, Correction J r M (D r)
  initial : ∀ {w L : ℝ}, 0 < w → 0 < L → w/L ≤ δ →
    ∀ {a : Preparation} {c N : ℝ} (z : Zone a c N) {e Rₘ C K F : ℝ}, 0 < F →
      LaunchResult J z e w L Rₘ C K F (D (w/L)) →
      LaunchStress.Initial v z W e w L Rₘ (C*K) F M (launch z e (J.state w L (D (w/L))))

theorem Geometry.fitted {δ : ℝ} (g : Geometry J W M D δ) : Fitted J W M D := by
  refine ⟨g.positive,?_⟩
  intro w pw
  filter_upwards [eventually_gt_atTop (0:ℝ),LaunchStress.shrink w g.scale] with L pl j
  exact ⟨pl,g.correction _ ⟨div_pos pw pl,j⟩,g.initial pw pl j⟩

theorem geometry (J : Gaps u) (o : IsOpen W) (i : faces v ⊆ W) :
    ∃ M : ℝ, ∃ D : ℝ → Ray.MatrixField, ∃ δ : ℝ, Geometry J W M D δ := by
  obtain ⟨P⟩ := Residual.profiles J
  obtain ⟨ε,M,p,m,t⟩ := Ray.solved P o i
  choose! S s using t
  obtain ⟨R,b⟩ := u.last.rolling
  obtain ⟨δ,f,h⟩ := (LaunchStress.faces_compact v).exists_cthickening_subset_open o i
  obtain ⟨η,g,j⟩ := LaunchStress.protection v
  let a := min (min ε δ) (min η (min R ((1/2)/M)))
  have ab := b.positive
  have bounds {r : ℝ} (d : r ≤ a) :
      r ≤ ε ∧ r ≤ δ ∧ r ≤ η ∧ r ≤ R ∧ M*r ≤ 1/2 := by
    simp only [a,le_min_iff] at d
    rw [mul_comm M]
    exact ⟨d.1.1,d.1.2,d.2.1,d.2.2.1,(le_div_iff₀ m).mp d.2.2.2⟩
  refine ⟨M,S,a,by unfold a; positivity,m,
    fun r e => (s r ⟨e.1,(bounds e.2).1⟩).1,?_⟩
  intro w L pw pl small
  obtain ⟨e,f,g,n,km⟩ := bounds small
  have pwl := div_pos pw pl
  obtain ⟨c,t',y,u⟩ := s _ ⟨pwl,e⟩
  intro a c' N z e Rₘ C K F pd r
  exact LaunchStress.assemble r pw pl m km pd c t' y u
    ((thickening_subset_cthickening _ _).trans ((cthickening_mono f _).trans h))
    b n (j _ ⟨pwl,g⟩)

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
