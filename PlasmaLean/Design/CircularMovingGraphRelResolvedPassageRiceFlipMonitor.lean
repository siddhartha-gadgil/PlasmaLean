/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlipTurns

/-! # Measurable side discrepancies on a spatially localized trajectory -/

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
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}


open Resolved.Maximal
variable {r : Measurement d} {A₀ D₀ U : Set Space} {G : ℝ → Phase → ℝ}
  {a₀ b₀ : I} {s δ η C : ℝ} {χ h : Space → ℝ} {u₀ : Jet Phase}

/-- A time-resolved quantity observed on the law, including held positions. -/
structure Monitor (f : Kinetic.Book → ℝ → ℝ) : Prop where
  meas : Measurable (Function.uncurry f)
  bound : ∀ z t, f z t ∈ Icc (0:ℝ) 1

namespace Monitor
variable {f : Kinetic.Book → ℝ → ℝ} {P : Measure Kinetic.Book}

theorem norm (m : Monitor f) (z : Kinetic.Book) (t : ℝ) : ‖f z t‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (m.bound z t).1]
  exact (m.bound z t).2

theorem path (m : Monitor f) (z : Kinetic.Book) (a b : ℝ) :
    IntegrableOn (f z) (Ioc a b) :=
  Integrable.of_bound (m.meas.comp measurable_prodMk_left).aestronglyMeasurable 1
    (ae_of_all _ (m.norm z))

variable [IsFiniteMeasure P]

theorem mean (m : Monitor f) (t : ℝ) :
    Integrable (fun z => f z t) P :=
  Integrable.of_bound (m.meas.comp measurable_prodMk_right).aestronglyMeasurable 1
    (ae_of_all _ fun z => m.norm z t)

theorem both (m : Monitor f) (a b : ℝ) :
    Integrable (Function.uncurry f) (P.prod (volume.restrict (Ioc a b))) :=
  Integrable.of_bound m.meas.aestronglyMeasurable 1 (ae_of_all _ fun z => m.norm z.1 z.2)

theorem value (m : Monitor f) (t : ℝ) :
    ‖∫ z, f z t ∂P‖ ≤ P.real univ := by
  refine (norm_integral_le_of_norm_le (integrable_const (1:ℝ)) (ae_of_all _
    fun z => m.norm z t)).trans_eq ?_
  rw [integral_const,smul_eq_mul,mul_one]

theorem average (m : Monitor f) :
    Measurable (fun t => ∫ z, f z t ∂P) :=
  (StronglyMeasurable.integral_prod_left m.meas.stronglyMeasurable).measurable

end Monitor

def patchGap (a : I) (A : Set Space) (ℓ : ℝ) (χ h : Space → ℝ)
    (z : Kinetic.Book) (t : ℝ) :=
  if trace ℓ z t ∈ A then |Bin.gap a χ h z (travel z t)| else 0

theorem watch_gap (a : I) (m : MeasurableSet A₀) (ℓ : ℝ) (c : Measurable χ)
    (q : ∀ x, χ x ∈ Icc (0:ℝ) 1) (j : Measurable h) :
    Monitor (patchGap a A₀ ℓ χ h) := by
  constructor
  · have s : MeasurableSet {u : Kinetic.Book × ℝ | trace ℓ u.1 u.2 ∈ A₀} :=
      m.preimage ((measurable_const (a:=ℓ⁻¹)).smul recovered_meas.snd.fst)
    have b : MeasurableSet (Bin.side a h) :=
      measurableSet_lt measurable_const
        (j.comp (recovered_meas.comp measurable_prodMk_right).snd.fst)
    have l : Measurable (Bin.label a h) := Measurable.ite b measurable_const measurable_const
    exact Measurable.ite s (continuous_abs.measurable.comp ((c.comp recovered_meas.snd.fst).sub
      (l.comp measurable_fst))) measurable_const
  intro z t
  unfold patchGap
  split
  · exact ⟨abs_nonneg _,Bin.gap_le q _ _ _ _⟩
  exact ⟨le_rfl,zero_le_one⟩

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
