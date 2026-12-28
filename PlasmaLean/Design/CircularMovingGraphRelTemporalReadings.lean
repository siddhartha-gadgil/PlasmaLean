/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTemporalResponse

/-! # All time windows at a prescribed sharp plane -/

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
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation

namespace Sections

open Sample

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {ψ : Space → ℝ} {t : ℝ}
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

variable {κ : ℝ≥0} {ρ h b M u z₀ : ℝ}



structure Windows (z Q₀ : ℝ) : Prop where
  weighted : ∀ a ∈ Icc (0:ℝ) 10, ∀ b ∈ Icc (0:ℝ) 10, a ≤ b →
    ∀ w : ℝ → ℝ, AbsolutelyContinuousOnInterval w a b →
      |∫ s in a..b, w s * sectionCurrent r z s| ≤ cost w a b * Q₀
  mean : ∀ a ∈ Icc (0:ℝ) 10, ∀ b ∈ Icc (0:ℝ) 10, a < b →
    |(∫ s in a..b, sectionCurrent r z s) / (b-a)| < Q₀ / (b-a)
  relaxation : ∀ a ∈ Icc (0:ℝ) 10, ∀ k : ℝ, 0 ≤ k →
    Response (sectionCurrent r z) k a 10 (filtered (sectionCurrent r z) k a) ∧
    ∀ b ∈ Icc a 10, |filtered (sectionCurrent r z) k a b| ≤ k * Q₀

variable {τ : ℝ} {d : Device τ b} {x₀ : Rel.Kernel.Zone d.a c 1}
    {y₀ : Rel.Kernel.Zone d.a c 0.9}
variable {r : MeteredRun d.v d.H x₀ y₀ ε P P₀ R N Q L s rate W C Λ tol}
variable {Q₀ : ℝ}

theorem windows (a : TimeControl r M) (z : z₀ ∈ Ioo (-SI.light) SI.light)
    (j : SharpReading r z₀ Q₀) : Windows r z₀ Q₀ := by
  have sub {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 10) (hy : y ∈ Icc (0:ℝ) 10) :
      uIcc x y ⊆ uIcc (0:ℝ) 10 := by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 10)]
    exact uIcc_subset_Icc hx hy
  have small {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 10) (hy : y ∈ Icc (0:ℝ) 10)
      (xy : x ≤ y) : |sharpFlux r x z₀ - sharpFlux r y z₀| < Q₀ := by
    obtain ⟨_,e,h⟩ := j.transfer x hx y hy xy
    rwa [← e]
  have bound {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 10) (hy : y ∈ Icc (0:ℝ) 10)
      (xy : x ≤ y) (w : ℝ → ℝ) (ac : AbsolutelyContinuousOnInterval w x y) :
      |∫ s in x..y, w s * sectionCurrent r z₀ s| ≤ cost w x y * Q₀ :=
    window_bound ((a.ac z).mono (sub hx hy)) ac xy (fun _ m =>
      (small ⟨hx.1.trans m.1,m.2.trans hy.2⟩ hy m.2).le)
  refine ⟨fun _ hx _ hy => bound hx hy,?_,?_⟩
  · intro x hx y hy l
    rw [(a.law z).primitive x hx y hy,abs_div,abs_of_pos (sub_pos.mpr l)]
    exact div_lt_div_of_pos_right (small hx hy l.le) (sub_pos.mpr l)
  intro x hx k pos
  refine ⟨response ((a.law z).integrable.mono_set (sub hx (by simp))) _,?_⟩
  intro y hy
  simpa only [filtered,memory_cost pos] using
    bound hx ⟨hx.1.trans hy.1,hy.2⟩ hy.1 _ (memory_ac k x y)


end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
