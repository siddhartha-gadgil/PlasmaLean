/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatTen
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFieldChange
public import PlasmaLean.Design.CircularMovingGraphRelHeatUniform

/-! # Uniform separation of the smooth reaction region from the wall -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
open Spatial Cuts PhotonCost Withdrawal
namespace Removal
open Distributed MeteredRun
open scoped Interval

variable {τ β c e M w Λ L F t A B C : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S₀ : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b₀ : Family J x e M 10} {U : ℝ → Space → Cell}

variable {ρ ε K Δ : ℝ} {α : Fin 6 → ℝ} {D : Set Space}
    {b : Family J x (chargeUnit ε) M 10}
    {d : BalancedPulse b W S₀ w Λ L F hi rate} {r : Measurement d}

/-- A compact SI installation independent of the layer profile and
the solution. The radius ρ is measured before dilation. -/
def installation (v : Device τ β) (ρ Λ : ℝ) :=
  Dilation.back (SI.light*Λ) ⁻¹' cthickening ρ (closure (outsideRegion v))

/-- A signal emitted anywhere in D at launch cannot reach the
complement of the vessel by the end of the pulse. -/
def Isolated (D V : Set Space) :=
  ∀ z ∈ D, ∀ z' ∉ V, SI.light * 10 < dist z z'

theorem Isolated.inside {V : Set Space} (m : Isolated D V) : D ⊆ V := by
  intro z i
  by_contra j
  have h := m z i z j
  rw [dist_self] at h
  exact (mul_pos light_pos (by norm_num : (0:ℝ) < 10)).asymm h

theorem install_compact (v : Device τ β) (ρ : ℝ) (l : 0 < Λ) :
    IsCompact (installation v ρ Λ) := by
  have h : IsCompact (cthickening ρ (closure (outsideRegion v))) := v.v.dom.co.cthickening
  have c := h.isClosed.preimage
    (show Continuous (Dilation.back (SI.light*Λ)) by unfold Dilation.back; fun_prop)
  simpa only [installation,c.closure_eq] using Dilation.scale_compact (mul_pos light_pos l) h.closure

theorem isolate (v : Device τ β) :
    ∃ ρ > (0:ℝ), ∀ᶠ Λ in atTop, Isolated (installation v ρ Λ) (vesselSI v Λ) := by
  obtain ⟨s,p,q⟩ := v.v.dom.co.exists_cthickening_subset_open v.wall.wall.op v.wall.gap
  refine ⟨s/2,half_pos p,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),LaunchStress.shrink 10 (half_pos p)] with Λ l i z m u k
  apply lt_of_not_ge
  intro a
  have j : dist (Dilation.back (SI.light*Λ) u) (Dilation.back (SI.light*Λ) z) ≤ s/2 := by
    have c := light_pos
    rw [Dilation.back,Dilation.back,dist_smul₀,Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((dist_comm u z).trans_le a) (by positivity)).trans ?_
    rw [show (SI.light*Λ)⁻¹ * (SI.light*10) = 10/Λ by field_simp]
    exact i
  have h := mem_cthickening_of_dist_le _ _ _ _ (show Dilation.back (SI.light*Λ) z ∈
    cthickening (s/2) (closure (outsideRegion v)) from m) j
  have n := cthickening_cthickening_subset (half_pos p).le (half_pos p).le _ h
  rw [add_halves] at n
  exact k (q n)

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
