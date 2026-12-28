/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialExteriorPeriodPulse
public import PlasmaLean.Design.CircularMovingGraphRelSpatialWallCausal
public import PlasmaLean.Design.CircularMovingGraphCutTube

/-! # Displaced meridians surround the moving kinetic sources -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
namespace ExteriorPeriod

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

/-- The boundary is the full offset torus. The margin excludes any path
from a kinetic source to this torus in ten seconds at speed at most c. -/
structure Body (v : TraceVacuum l j A₀ B₀ D₀ E₀) (W : Set Space) (Λ : ℝ)
    (J : AnglePoint → Space) (B : Set Space) : Prop where
  op : IsOpen B
  outer : closure B ⊆ Dilation.back (SI.light*Λ) ⁻¹' W
  inner : closure (Dilation.back (SI.light*Λ) ⁻¹' core v.S v.w) ⊆ B
  boundary : frontier B = range J
  gap : ∀ z ∈ wallSourceRegion v Λ, ∀ w ∉ B, SI.light*10 < dist z w

private theorem launch_boundary (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    {d : ℝ} (pd : 0 < d) :
    frontier (Dilation.back d ⁻¹' core v.S v.w) = range (d • torusMap v.S v.w) := by
  have f : frontier (core v.S v.w) = range (torusMap v.S v.w) := by
    apply Subset.antisymm
    · exact component_frontier v.dom.outer.periodicTorus.isCompact_range_torusMap.isClosed _
    rintro _ ⟨q,rfl⟩
    rw [v.dom.oo.frontier_eq]
    refine ⟨?_,fun h => pathComponentIn_subset h (mem_range_self q)⟩
    rw [← w.last,← w.outer,← Ψ.image_closure,o.closure_core_eq w.ref.oo]
    exact ⟨_,Or.inr (mem_range_self q),rfl⟩
  rw [frontier_scale pd,f]
  ext z
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨q,by rw [Pi.smul_apply,hq,Dilation.back,smul_inv_smul₀ pd.ne']⟩
  rintro ⟨q,rfl⟩
  rw [mem_preimage,Pi.smul_apply,Dilation.back,inv_smul_smul₀ pd.ne']
  exact mem_range_self _

private theorem distance_to_frontier {A : Set Space} {z x : Space} {R : ℝ}
    (off : z ∉ closure A) (clear : z ∉ cthickening R (frontier A))
    (hx : x ∈ closure A) : R < dist z x := by
  apply lt_of_not_ge
  intro d
  have m : x ∉ A := fun h => off (subset_closure ((Cuts.side clear d).mp h))
  exact clear (mem_cthickening_of_dist_le z x R (frontier A)
    ⟨hx,fun h => m (interior_subset h)⟩ d)

/-- The margin is quantitative. The closed source radius is 13 light
seconds and the exclusion radius at the shifted boundary is 23. -/
private theorem source_gap (v : TraceVacuum l j A₀ B₀ D₀ E₀) (pl : 0 < Λ)
    {B : Set Space} (inside : closure (Dilation.back (SI.light*Λ) ⁻¹' core v.S v.w) ⊆ B)
    (away : frontier B ⊆ region v W (SI.light*Λ)) :
    ∀ z ∈ wallSourceRegion v Λ, ∀ w ∉ B, SI.light*10 < dist z w := by
  intro z hz w hw
  have pd := mul_pos light_pos pl
  rw [wallSourceRegion,← closure_scale pd,
    isClosed_closure.cthickening_eq_biUnion_closedBall
      (mul_nonneg light_pos.le (by norm_num : (0:ℝ) ≤ 13)),mem_iUnion] at hz
  obtain ⟨x,hx⟩ := hz
  obtain ⟨h,dx⟩ := mem_iUnion.mp hx
  have ne : B ≠ univ := fun e => hw (e.symm ▸ mem_univ _)
  obtain ⟨u,hu,eq⟩ := exists_mem_frontier_infDist_compl_eq_dist (inside h) ne
  have out := away hu
  have d := distance_to_frontier ((region_exterior v W pd out).2)
    (collar_iff.mp out.2).2 h
  have ub : dist u x ≤ dist x z + dist z w := by
    rw [dist_comm,← eq]
    exact (infDist_le_dist_of_mem (show w ∈ Bᶜ from hw)).trans (dist_triangle x z w)
  rw [mem_closedBall,dist_comm] at dx
  linarith

theorem body_exists (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (pl : 0 < Λ) {J : AnglePoint → Space}
    (h : EnclosesAt v W (SI.light*Λ) J) (mem : ∀ q, J q ∈ region v W (SI.light*Λ)) :
    ∃ B, Body v W Λ J B := by
  obtain ⟨Φ,_,face,inside,out⟩ := h
  have pd := mul_pos light_pos pl
  let A := Dilation.back (SI.light*Λ) ⁻¹' core v.S v.w
  have op : IsOpen A := v.dom.oo.preimage (by unfold Dilation.back; fun_prop)
  have bd : frontier (Φ '' A) = range J := by
    rw [← Φ.image_frontier,show frontier A = _ from launch_boundary w pd,
      ← range_comp,show Φ ∘ ((SI.light*Λ) • torusMap v.S v.w) = J from funext face]
  refine ⟨_,Φ.isOpenMap _ op,?_,inside,bd,source_gap (W:=W) v pl inside ?_⟩
  · rw [← Φ.image_closure]
    exact out
  rw [bd]
  exact range_subset_iff.mpr mem

/-- The same open body encloses the support of all six phase cells, all
reaction powers and all field deviations throughout the full pulse. -/
theorem Body.sources {B : Set Space} {J : AnglePoint → Space} (h : Body v W Λ J B)
    (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁) (pl : 0 < Λ)
    {t : ℝ} (ht : t ∈ Icc 0 10) {z : Space} (hz : z ∈ r.origins t) :
    z ∈ B ∧ ∀ u ∉ B, SI.light*10 < dist z u := by
  have g := h.gap z (r.origins_subset w pl ht hz)
  refine ⟨?_,g⟩
  by_contra e
  exact (mul_pos light_pos (by norm_num : (0:ℝ) < 10)).not_ge
    (by simpa only [dist_self] using (g z e).le)

end ExteriorPeriod
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
