/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarAveraged

/-! # A uniform quadratic envelope for transverse current -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

theorem relax_packed {A : ℝ} {u : Cell} (p : Kinetic.Packed par A L u) (h : A ≤ C) :
    Kinetic.Packed par C L u :=
  ⟨p.nonneg.trans h,p.box.mono h,p.fuel,p.support⟩

theorem narrow {F : ℝ × ℝ → ℝ} (ph : 0 ≤ h) (ht : h ≤ T) {A : ℝ} (pa : 0 ≤ A)
    (m : ∀ᵐ z ∂Planar.slab T, ‖F z‖ ≤ A) :
    |∫ z in front h, F z| ≤ A * (2*h^2) := by
  rw [← Real.norm_eq_abs]
  exact (norm_setIntegral_le_of_norm_le_const_ae (front_finite h)
    (ae_mono (front_le ht) m)).trans (mul_le_mul_of_nonneg_left (front_area ph) pa)

theorem one_bound (d : Calibrated) (par : Parameters) (e M P D T : ℝ)
    (pc : 0 ≤ C) (s : Pulse.Sample.Singular L angle) (i : Fin 6) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Z : ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
      (r : Realization T e M P D Z L d par angle H l r₀), r.C ≤ C →
        ∀ h ∈ Icc 0 T,
          |(∫ z in front h, generator e L angle H (linePhase r.b r.g) i z) +
            (∫ z in front h, reagent d par L (linePhase r.b r.g) i z)| ≤ K*h^2 := by
  have q := probe_place i (velocity_smooth L i) (velocity_compact L i)
  obtain ⟨J,pJ,y⟩ := source_probe_bound d par C L pc q
  obtain ⟨B,pB,x⟩ := action_probe_bound e (D+drivenEnvelope e M P D T par) par C pc q
    (ν:=fun i p => angle i ‖p‖) s
  refine ⟨2*(B+J),by positivity,?_⟩
  intro Z H l r₀ r cap h ht
  have p := r.solution.bounds.packed.mono (fun _ u => relax_packed u cap)
  have u : ∀ᵐ z ∂Planar.slab T, ‖generator e L angle H (linePhase r.b r.g) i z‖ ≤ B := by
    filter_upwards [p,r.solution.fields r.incident] with z a b
    exact x _ a _ _ b.1 b.2
  have v : ∀ᵐ z ∂Planar.slab T, ‖reagent d par L (linePhase r.b r.g) i z‖ ≤ J :=
    p.mono (fun _ a => y _ a)
  apply (abs_add_le _ _).trans
  apply (add_le_add (narrow ht.1 ht.2 pB u) (narrow ht.1 ht.2 pJ v)).trans
  exact le_of_eq (by ring)

/-- The same constant is valid on every meridional column at a fixed
field and phase bound. It uses no angular regularity of the selection. -/
theorem drive_bound (d : Calibrated) (par : Parameters) (e M P D T : ℝ)
    (pc : 0 ≤ C) (s : Pulse.Sample.Singular L angle) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Z : ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
      (r : Realization T e M P D Z L d par angle H l r₀), r.C ≤ C →
        ∀ h ∈ Icc 0 T,
          |drive d par e L angle H (linePhase r.b r.g) h| ≤ K*h^2 := by
  choose K p u using one_bound d par e M P D T pc s
  refine ⟨∑ i, |charges e i| * K i,Finset.sum_nonneg (fun i _ =>
    mul_nonneg (abs_nonneg _) (p i)),?_⟩
  intro Z H l r₀ r cap h ht
  rw [drive,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (u i r cap h ht) (abs_nonneg _)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
