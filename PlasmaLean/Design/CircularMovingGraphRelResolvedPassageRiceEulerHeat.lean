/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerMoment

/-! # Material kinetic energy summed over both-way crossing histories -/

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

namespace Tally
variable {P : Fin 4 → Measure Kinetic.Book} {r : Measurement d}

def joules (i : Fin 4) (s : Kinetic.State) := SI.kinetic i s.2.2

/-- Each physical encounter contributes its kinetic energy. This quantity
includes returns and all helium passages subsequent to thermalization. -/
def heat (A : Set Space) (σ : ℝ) (P : Fin 4 → Measure Kinetic.Book) :=
  ∑ i : Fin 4, ∫⁻ z, ENNReal.ofReal (marked A σ (joules i) z) ∂P i

/-- The same chart and path laws support the joint phase trace for either
direction. The measured transfer uses physical momentum directly. -/
structure Law (r : Measurement d) (A : Set Space) (X : Gross.Angle → Space)
    (P : Fin 4 → Measure Kinetic.Book) : Prop where
  phase : ∃ j : Chart A X, ∀ (i : Fin 4) (σ : ℝ), |σ| = 1 →
    ∀ g : Kinetic.State → ℝ, Continuous g → Trace A σ (P i) g (flux j x i σ g)
  radial : ∀ (i : Fin 4) (σ s : ℝ), |σ| = 1 → |s| = 1 →
    ∀ φ : Space → ℝ, Continuous φ → IsotropicFlux.SymmetricWeight φ →
      Trace A σ (P i) (fun z => |φ z.2.2|) (r.transfer X i φ s I)
  energy : ∀ σ : ℝ, |σ| = 1 → heat A σ P = ENNReal.ofReal (Gross.energy x X I / 2)

theorem kinetic_trace (j : Chart A X) (h : d.Preserved y r.cells)
    (f : Set.range X ⊆ protectedSI v W w Λ)
    (t : ∀ (i : Fin 4) (σ : ℝ), |σ| = 1 → ∀ g : Kinetic.State → ℝ, Continuous g →
      Trace A σ (P i) g (flux j x i σ g)) (i : Fin 4) (e : |σ| = 1) :
    Trace A σ (P i) (joules i) (r.transfer X i (SI.kinetic i) σ I) := by
  have a := t i σ e (joules i) ((SI.smooth i).continuous.comp
    (continuous_snd.comp continuous_snd))
  have z : ∀ s : Kinetic.State, 0 ≤ SI.kinetic i s.2.2 :=
    fun _ => Gross.Cone.kinetic_nonneg i _
  have l := momentum j r h f i e e (SI.smooth i).continuous (IsotropicFlux.kinetic i)
  have b : (fun s : Kinetic.State => |SI.kinetic i s.2.2|) = joules i :=
    funext fun s => abs_of_nonneg (z s)
  rw [b] at l
  rwa [← l]

theorem surface_law (j : Chart A X) (h : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (q : closure A ⊆ protectedSI v W w Λ)
    (f : Set.range X ⊆ protectedSI v W w Λ) (bd : frontier A ⊆ X '' angularCell)
    (o : protectedSI v W w Λ ⊆ D)
    (p : ∀ i, Kinetic.Dynamics D r.system i (P i)) : Law r A X P := by
  have t := fun (i : Fin 4) (σ : ℝ) (s : |σ| = 1) (g : Kinetic.State → ℝ)
    (c : Continuous g) => surface_trace j r h reg q f bd o (p i) s c
  refine ⟨⟨j,t⟩,?_,?_⟩
  · intro i σ s a b φ c k
    rw [← momentum j r h f i a b c k]
    exact t i σ a _ (c.abs.comp (continuous_snd.comp continuous_snd))
  intro σ s
  have e := fun i => kinetic_trace j h f t i s
  have b (i : Fin 4) : 0 ≤ᵐ[P i] marked A σ (joules i) := by
    filter_upwards [(e i).converges] with z u
    exact ge_of_tendsto u (Eventually.of_forall fun _ =>
      reading_nonneg _ _ (fun _ _ => Gross.Cone.kinetic_nonneg i _) _)
  rw [← r.joules_half h f j.smooth s measurableSet_Icc Subset.rfl,
    Measurement.joulesAt,ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl ?_
    intro i _
    rw [← (e i).mean,ofReal_integral_eq_lintegral_ofReal (e i).integrable (b i)]
  intro i _
  rw [← (e i).mean]
  exact integral_nonneg_of_ae (b i)

end Tally

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
