/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalTrialBound

/-! # Weak extraction with a restricted set of species -/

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

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast
variable {t : ℝ} (A₀ : Set (Fin 6))

theorem tested_mask {f : Species.Phase → ℝ} {g : ℕ → Species.Phase → ℝ}
    (q : Onset.tested g f) :
    Onset.tested (fun n => (Mild.marked A₀).indicator (g n)) ((Mild.marked A₀).indicator f) := by
  intro φ c k
  have a : IsClopen (Mild.marked A₀) :=
    (isClopen_discrete A₀).preimage (continuous_fst.comp continuous_snd)
  have l : HasCompactSupport ((Mild.marked A₀).indicator φ) := by
    refine HasCompactSupport.of_support_subset_isCompact k.isCompact ?_
    intro z h
    apply subset_tsupport
    intro i
    exact h (indicator_apply_eq_zero.mpr (fun _ => i))
  have w (u : Species.Phase → ℝ) (x) :
      (Mild.marked A₀).indicator u x * φ x = u x * (Mild.marked A₀).indicator φ x := by
    by_cases j : x ∈ Mild.marked A₀ <;> simp [j]
  simp_rw [w]
  exact q _ (a.continuous_indicator c) l

theorem selected_bound (h : Test χ) {s : ℕ → ℝ} (w : Tendsto s atTop (𝓝 t))
    {f : Species.Phase → ℝ} {g : ℕ → Species.Phase → ℝ}
    (m : MemLp f 2 Species.ν) (q : Onset.tested g f)
    (e : ∀ᶠ n in atTop, Bound ((Mild.marked A₀).indicator (g n - eval χ (s n))) η) :
    Bound ((Mild.marked A₀).indicator (f - eval χ t)) η := by
  have i := (measurable_marked A₀).nullMeasurableSet (μ:=Species.ν)
  simp only [indicator_sub'] at e ⊢
  have p := e.exists.choose_spec.nonneg
  apply Onset.lower ((m.indicator i).sub ((trial_mem h t).indicator i)) p e
  intro φ c a
  have l : MemLp φ 2 Species.ν := c.memLp_of_hasCompactSupport a
  have j (u : Species.Phase → ℝ) (d : MemLp u 2 Species.ν) (z : ℝ) :
      (∫ x, (u - (Mild.marked A₀).indicator (eval χ z)) x * φ x ∂Species.ν) =
      (∫ x, u x * φ x ∂Species.ν) -
        ∫ x, (Mild.marked A₀).indicator (eval χ z) x * φ x ∂Species.ν := by
    simp only [Pi.sub_apply, sub_mul]
    exact integral_sub (d.integrable_mul l) (((trial_mem h z).indicator i).integrable_mul l)
  rw [j _ (m.indicator i)]
  refine ((tested_mask A₀ q φ c a).sub (tested_mask A₀ (weak_trial h w) φ c a)).congr' ?_
  filter_upwards [e] with n b
  exact (j _ (by
    have r := b.mem.add ((trial_mem h (s n)).indicator i)
    rwa [sub_add_cancel] at r) _).symm

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
