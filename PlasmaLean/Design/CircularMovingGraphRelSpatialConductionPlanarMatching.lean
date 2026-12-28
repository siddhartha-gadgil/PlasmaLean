/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarTrace

/-! # Matching signed shell circulation and vanishing core circulation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Vacuum Forms Stress CoilControl CoilControl.SmoothBoundary
open PhaseData CurvedFace Fields.QSRank Design.RationalStellarator
variable {Ψ : Space ≃ₜ Space} {i : CurvedFace} {R z : ℝ → ℝ → ℝ}
    {B F : Space → Space} {U D : Set Space} {σ : ℝ}

variable {K V W : Set Space} {l : ℝ} {j : Jet K 0} {A X Y Z : AnglePoint → Space}
    {v : TraceVacuum l j A X Y Z} {H : Space → Space} {μ p q b C ρ : ℝ} {o : CurvedFace}
    (w : WallData v H μ p q b i o U V D W Ψ C)

private theorem moved_closure (h : i.Outward (core i.R i.z))
    (m : movedPoint Ψ i = torusMap R z)
    (d : Ψ '' core i.R i.z = core R z) (u : AnglePoint) :
    torusMap R z u ∈ closure (core R z) := by
  rw [← d,← Ψ.image_closure,i.closure_core_eq h,← m]
  exact ⟨_,Or.inr (mem_range_self u),rfl⟩

include w

private theorem nested : closure (core v.R v.z) ⊆ core v.S v.w := by
  rw [← w.outer,← w.inner,← Ψ.image_closure]
  exact image_mono w.ref.nest

private theorem shell :
    closure (core v.S v.w \ closure (core v.R v.z)) =
      closure (core v.S v.w) \ core v.R v.z := by
  have h := congrArg (fun s => Ψ '' s) (i.closure_annulus o w.ref.oi w.ref.nest)
  simpa only [CurvedFace.annulus,image_sdiff Ψ.injective,Ψ.image_closure,w.inner,w.outer] using h

/-- The core field has zero circulation at every corrected meridian. -/
theorem core_zero (φ : ℝ) : Stress.meridional (torusMap v.R v.z) v.F φ = 0 := by
  have dom : closure (core v.R v.z) ⊆ domain :=
    fun _ h => body_axial v (subset_closure (nested w h))
  obtain ⟨G,cg,div,eq⟩ := longitude_test v.coreVac v.dom.ci v.dom.first dom
  have zero : (∫ x in Ψ '' core i.R i.z, fieldDiv G x) = 0 := by
    rw [w.inner]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => div x (subset_closure hx)
  obtain ⟨s,hs⟩ := oriented w.reg i w.first
  have m := moved_closure w.ref.oi w.first w.inner
  rw [w.reg.gauss i w.ref.oi w.axis w.ref.dom.ci cg,neg_eq_zero,
    longitude_flux v.dom.inner v.coreVac v.dom.first m w.reg w.first hs eq φ] at zero
  exact (mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left two_pi_pos.ne')).resolve_left hs.nz

private theorem flux_match (G : Space → Space) (cg : ContDiff ℝ 1 G)
    (div : ∀ x ∈ closure (core v.S v.w \ closure (core v.R v.z)), fieldDiv G x = 0) :
    movedFlux Ψ i G = movedFlux Ψ o G := by
  have zero : (∫ x in Ψ '' (core o.R o.z \ core i.R i.z), fieldDiv G x) = 0 := by
    rw [image_sdiff Ψ.injective,w.outer,w.inner]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    apply div
    rw [shell w]
    exact ⟨subset_closure hx.1,hx.2⟩
  rw [w.reg.div_change (w.ref.dom.oo.measurableSet.diff w.ref.dom.oi.measurableSet) cg,
    shell_gauss i o w.ref.oi w.ref.oo w.ref.dom.ci w.ref.dom.co w.axis w.ref.nest
      (flux_divergence (w.reg.smooth.of_le (by norm_num)) w.reg.invert cg).1] at zero
  exact sub_eq_zero.mp zero

/-- Homology of the two oriented meridians on the closed shell,
proved with a single Gauss test. The azimuths may be unrelated.
The vacuum equation is needed only in the open shell. -/
theorem signed_match (oi : Oriented Ψ i (torusMap v.R v.z) σ)
    (oo : Oriented Ψ o (torusMap v.S v.w) ρ) (φ ψ : ℝ) :
    σ * Stress.meridional (torusMap v.R v.z) v.G φ =
    ρ * Stress.meridional (torusMap v.S v.w) v.G ψ := by
  let L := core v.S v.w \ closure (core v.R v.z)
  have cl : closure L = closure (core v.S v.w) \ core v.R v.z := shell w
  have cp : IsCompact (closure L) := by rw [cl]; exact v.dom.co.diff v.dom.oi
  have inc : closure L ⊆ v.V := by rw [cl]; exact v.dom.middle
  have dom : closure L ⊆ domain := by rw [cl]; exact fun _ h => body_axial v h.1
  obtain ⟨G,cg,div,eq⟩ := longitude_test v.shellVac cp inc dom
  have a (u) : torusMap v.R v.z u ∈ closure L := by
    rw [cl]
    exact ⟨subset_closure (nested w (moved_closure w.ref.oi w.first w.inner u)),
      fun h => pathComponentIn_subset h (mem_range_self u)⟩
  have b (u) : torusMap v.S v.w u ∈ closure L := by
    rw [cl]
    exact ⟨moved_closure w.ref.oo w.last w.outer u,
      fun h => pathComponentIn_subset (v.dom.nested h) (mem_range_self u)⟩
  have m := flux_match w G cg div
  rw [longitude_flux v.dom.inner v.shellVac inc a w.reg w.first oi eq φ,
    longitude_flux v.dom.outer v.shellVac inc b w.reg w.last oo eq ψ] at m
  exact mul_left_cancel₀ two_pi_pos.ne' m

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
