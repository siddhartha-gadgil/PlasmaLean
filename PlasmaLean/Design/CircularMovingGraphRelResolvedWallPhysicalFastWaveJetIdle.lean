/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetAsh

/-! # Inactive rates drop out of the strong normalized response -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Exposure
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

theorem kernel_same (r : Physical d L hi α K) {c : Spectrum}
    (m : ∀ i : Fin 6, i ≠ 3 → i ≠ 5 → a.k i = c.k i)
    (n : ∀ i : Fin 6, i ≠ 3 → i ≠ 5 → (i ∈ a.lost ↔ i ∈ c.lost))
    (s : ℝ) :
    a.kernel (chargeUnit ε) L s (pack (driver r)) =
      c.kernel (chargeUnit ε) L s (pack (driver r)) := by
  rw [Spectrum.kernel,Spectrum.kernel,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    (a.mask s).read,(c.mask s).read]
  exact read_ext r (a.mask s) (c.mask s) (fun y i j _ => by
    simp only [Spectrum.multiplier,m _ i j,n _ i j])

theorem kernel_idle (r : Physical d L hi α K)
    (h : ∀ i : Fin 6, i ≠ 3 → i ≠ 5 → a.k i = 0 ∧ i ∉ a.lost) (s : ℝ) :
    a.kernel (chargeUnit ε) L s (pack (driver r)) = baseline r := by
  have u : Mask (fun _ => 1) 1 := ⟨measurable_const,fun _ => (abs_one).le⟩
  rw [Spectrum.kernel,ContinuousLinearMap.comp_apply,(a.mask s).read]
  refine (read_ext r (a.mask s) u ?_).trans ?_
  · intro y i j g
    obtain ⟨k,l⟩ := h y.1 i j
    simp [Spectrum.multiplier,k,l,g]
  refine (Exposure.read_mul (chargeUnit ε) L 1 (Lp.memLp (pack (driver r)))).trans ?_
  rw [one_smul]
  exact current_pack _ _ (driver_mem r)

theorem term_idle (r : Physical d L hi α K)
    (h : ∀ i : Fin 6, i ≠ 3 → i ≠ 5 → a.k i = 0 ∧ i ∉ a.lost) :
    term a (chargeUnit ε) L (fun _ => pack (driver r)) = jet r 0 0 := by
  have z (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
      a.applyTo (chargeUnit ε) L (fun _ => pack (driver r)) s = s • baseline r := by
    rw [Spectrum.applyTo]
    simp only [kernel_idle r h,setIntegral_const,Real.volume_real_Ioc_of_le hs.1.le,sub_zero]
  rw [term,setIntegral_congr_fun measurableSet_Ioc z,integral_smul_const,
    ← intervalIntegral.integral_of_le zero_le_one,integral_id,jet_zero]
  norm_num

variable {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

theorem Track.identify (h : Track a y α) {i : Fin 6} {r : ℝ}
    (p : Tendsto (fun n => α n i/y n) atTop (𝓝 r)) :
    a.k i = r ∧ i ∉ a.lost := by
  have l : i ∉ a.lost := fun k =>
    ((p.eventually (gt_mem_nhds (lt_add_one r))).and
      ((h.diverge i k).eventually (eventually_ge_atTop (r+1)))).exists.elim
        (fun _ j => j.1.not_ge j.2)
  exact ⟨tendsto_nhds_unique (h.finite _ l) p,l⟩

theorem Track.idle {β : Fin 6 → ℝ} (r₀ : Physical d L hi β K₀)
    (h : Track a y α) (hL : b.Q ≤ L)
    (k : ∀ i : Fin 6, i ≠ 3 → i ≠ 5 →
      Tendsto (fun n => α n i / y n) atTop (𝓝 0)) (p : 0 < η) :
    ∀ᶠ n in atTop, ∀ {K'} (r : Physical d L hi (α n) K'),
      ‖((1/y n)^2)⁻¹ • regular r (1/y n) - jet r₀ 0 0‖ ≤ η := by
  have f : ∀ i : Fin 6, i < 3 → Tendsto (fun n => α n i / y n) atTop (𝓝 0) :=
    fun i v => k i v.ne (ne_of_lt (v.trans (by norm_num)))
  rw [← term_idle (a:=a) r₀ (fun i u v => h.identify (k i u v))]
  exact h.maxwell d (h.constant r₀ f) continuousOn_const hL
    (fun i z => f i (by rcases z with rfl|rfl <;> norm_num)) p
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
