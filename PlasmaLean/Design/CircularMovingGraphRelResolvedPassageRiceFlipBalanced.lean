/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlipQuiet

/-! # Exact balance of held-side indicators, including pre-birth and post-termination portions -/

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

theorem support_fraction (o : IsOpen A) (p : 0 < δ) :
    tsupport (Mollifier.fraction δ A) ⊆ cthickening δ A := by
  apply closure_minimal _ isClosed_cthickening
  intro x h
  by_contra k
  apply h
  apply Mollifier.fraction_outside p o.measurableSet
  intro z m j
  exact k (thickening_subset_cthickening _ _
    (mem_thickening_iff.mpr ⟨z,j,by rw [dist_comm]; exact m⟩))

theorem side_balance (h : d.Preserved y r.cells) (reg : Cuts.Regular D)
    (p : Process D r.system i P) (ab : a₀ ≤ b₀)
    (a : Cuts.Regular A) (o : IsOpen A) (k : Bornology.IsBounded A)
    (q : closure A ⊆ protectedSI v W w Λ) :
    (∫ z, side A z b₀ - side A z a₀ ∂P) = 0 := by
  have := p.finite
  let F := fun (δ : ℝ) (z : Kinetic.Book) =>
    Mollifier.fraction δ A (particlePosition z b₀) -
      Mollifier.fraction δ A (particlePosition z a₀)
  have tend : Tendsto (fun δ => ∫ z, F δ z ∂P) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z, side A z b₀ - side A z a₀ ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with δ (e : 0 < δ)
      have j := (Mollifier.smooth_fraction k e).continuous.measurable
      exact ((j.comp (recovered_meas.comp measurable_prodMk_right).snd.fst).sub
        (j.comp (recovered_meas.comp measurable_prodMk_right).snd.fst)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with δ (e : 0 < δ)
      filter_upwards with z
      unfold F
      rw [Real.norm_eq_abs,abs_le]
      obtain ⟨a₁,a₂⟩ := Mollifier.range e A (particlePosition z a₀)
      obtain ⟨b₁,b₂⟩ := Mollifier.range e A (particlePosition z b₀)
      constructor <;> linarith
    filter_upwards [avoid a p a₀.property,avoid a p b₀.property] with z i j
    apply tendsto_const_nhds.congr'
    filter_upwards [fraction_eventually o i,fraction_eventually o j] with δ α β
    unfold F
    rw [α,β]
    rfl
  obtain ⟨e,j,u⟩ := k.isCompact_closure.exists_cthickening_subset_open protectedSI_open q
  apply tendsto_nhds_unique tend
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds j)]
    with δ (g : 0 < δ) l
  exact (smooth_balance h reg p ab (Mollifier.smooth_fraction k g)
    ((support_fraction o g).trans ((cthickening_mono (le_of_lt l) _).trans
      ((cthickening_subset_of_subset _ subset_closure).trans u)))).symm

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
