/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCharts

/-! # Absolute bounds on all charted cuts in the verified homogeneous region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Gross

variable {a : Rel.Kernel.Preparation} {c : ℝ} (x : Rel.Kernel.Zone a c 1)

def Uniform (K D frac joules : ℝ) : Prop :=
  ∀ (X : Angle → Space) (A : Set Space), Chart X A K →
    ∀ g : Signals, Exact x X A g D → Limited x (D • X) (region A D) g frac joules

theorem uniform (K : ℝ) {frac joules : ℝ} (p : 0 < frac) (h : 0 < joules) :
    ∀ᶠ Λ : ℝ in atTop, Uniform x K (SI.light*Λ) frac joules :=
  (tendsto_id.const_mul_atTop light_pos).eventually (chart_size x K p h)

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {y : Rel.Kernel.Zone a c 0.9}

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)


/-- After the common scale has been chosen, even an adaptively chosen
chart is admissible if its reference area to volume ratio is controlled
and its closed cell is in the homogeneous region. -/
theorem family {A : Set Space} {X : Angle → Space} {B frac joules : ℝ}
    (pl : 0 < Λ) (h : Uniform x B (SI.light*Λ) frac joules) (c : Chart X A B)
    (face : range X ⊆ closure A)
    (sub : region (closure A) (SI.light*Λ) ⊆ quietCore v (SI.light*Λ)) :
    let D := SI.light*Λ
    Flat r.system (D • X) (phase x) ∧ Exact x X A r.input.state.signals D ∧
      Limited x (D • X) (region A D) r.input.state.signals frac joules := by
  have n := launch r pl c.regular.op.measurableSet ((image_mono subset_closure).trans sub)
  have e := exact_totals x X A _ _ (mul_pos light_pos pl) c.positive n
  refine ⟨flat r pl ?_,e,h X A c _ e⟩
  rintro _ ⟨q,rfl⟩
  exact sub ⟨X q,face (mem_range_self _),rfl⟩

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
