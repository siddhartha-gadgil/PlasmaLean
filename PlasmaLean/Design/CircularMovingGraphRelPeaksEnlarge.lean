/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPeaksProtected

/-! # Comparison of nearby positive detector widths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval NNReal
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening
open Conduction.Transit Conduction.Bands GraphMetric.Cuts MeteredRun

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}



variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    {J : Set Space} {B : ℝ × ℝ → Space}


variable {u z t : ℝ} {A : ℝ → ℝ → ℝ}

theorem slabRate_enlarge (he : 0 < ε) {h u B : ℝ} (ph : 0 < h)
    (hu : h ≤ u) (twice : u ≤ 2*h) (b : 0 ≤ B) (z t : ℝ)
    (m : slabRate r z u t ≤ B) : slabRate r z h t ≤ 2*B := by
  have a : Bands.strip z h ⊆ Bands.strip z u :=
    fun _ hx => (show _ ≤ h from hx).trans hu
  have l := setIntegral_mono_set (f:=observation r t)
    (Sections.obs_int (r:=r) he t).restrict (ae_of_all _ fun _ => abs_nonneg _)
      (ae_of_all _ (fun _ => @a _))
  have pu := ph.trans_le hu
  rw [slabRate,inv_mul_le_iff₀ (by positivity : 0 < 2*h)]
  rw [slabRate,inv_mul_le_iff₀ (by positivity : 0 < 2*u)] at m
  exact l.trans (m.trans (by nlinarith [mul_le_mul_of_nonneg_right twice b]))

theorem finite_widths {w : ℝ} (pw : 0 < w) :
    ∃ s : Set ℝ, s.Finite ∧ s ⊆ Ioc (0:ℝ) 1 ∧
      ∀ h ∈ Icc w 1, ∃ u ∈ s, h ≤ u ∧ u ≤ 2*h := by
  obtain ⟨s,a,f,u⟩ := (isCompact_Icc (a:=w) (b:=1)).finite_cover_balls (half_pos pw)
  let F (x : ℝ) := min 1 (x+w/2)
  refine ⟨F '' s,f.image F,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨lt_min zero_lt_one (by linarith [(a hy).1]),min_le_left ..⟩
  intro h hh
  obtain ⟨y,hy,k⟩ := mem_iUnion₂.mp (u hh)
  have d := mem_ball.mp k
  rw [Real.dist_eq,abs_lt] at d
  exact ⟨F y,mem_image_of_mem _ hy,le_min hh.2 (by linarith [d.2]),
    (min_le_right ..).trans (by linarith [d.1,hh.1])⟩

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
