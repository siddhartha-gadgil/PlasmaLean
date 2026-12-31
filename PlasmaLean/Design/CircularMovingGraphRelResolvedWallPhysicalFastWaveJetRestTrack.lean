/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetMaxwellTrack
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedStaticFree

/-! # A constant drive when the launched species have vanishing exposures -/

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

variable {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

theorem moving_fuels (d : Loaded b W S w Λ) (α : Fin 6 → ℝ) :
    moving d (Mixed.fuels α) = moving d α := by
  funext t z
  rcases z with ⟨u,j,v⟩
  rw [moving,moving,angular_formula,angular_formula]
  by_cases h : j < 3
  · simp only [Mixed.clock,Mixed.fuels,ite_eq_left h]
  simp only [Mixed.piece_vanish _ j h,mul_zero,add_zero]

theorem Track.static (d : Loaded b W S w Λ) (h : Track a y α)
    (r : ∀ i : Fin 6, i < 3 → Tendsto (fun n => α n i / y n) atTop (𝓝 0))
    (T : ℝ) (p : 0 < η) :
    ∀ᶠ n in atTop, ∀ t > (0:ℝ), y n*t ≤ T →
      Angular.Bound (moving d (α n) t - launch x (chargeUnit ε)
        (J.state w Λ (S (w/Λ)))) η ∧
      Angular.Bound (transport d (moving d (α n) t) -
        transport d (launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))))) η := by
  obtain ⟨τ,u,o⟩ := static_six d.profile.data (magnet_cont d) p
  have j : Tendsto (fun n => 1/y n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop h.high
  have g : Tendsto (fun n => ((1+α n 0+α n 2+α n 1)/y n)*T) atTop (𝓝 0) := by
    simpa only [add_div,add_zero,zero_mul] using
      (((j.add (r 0 (by norm_num))).add (r 2 (by norm_num))).add (r 1 (by norm_num))).mul_const T
  filter_upwards [g.eventually (gt_mem_nhds u)] with n b t l e
  rw [← moving_fuels]
  have m : ∀ i, 0 ≤ Mixed.fuels (α n) i := by
    intro i
    unfold Mixed.fuels
    split
    · exact h.pos n i
    exact le_rfl
  refine o _ m t l.le ?_
  have h₀ := h.pos n 0
  have h₁ := h.pos n 1
  have h₂ := h.pos n 2
  have r : Angular.six (Mixed.fuels (α n)) ≤ 1+α n 0+α n 2+α n 1 := by
    apply max_le
    · exact le_add_of_nonneg_right h₁
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_of_nonneg (m i)]
    fin_cases i <;> norm_num [Mixed.fuels] <;> linarith only [h₀,h₁,h₂]
  apply (mul_le_mul_of_nonneg_right r l.le).trans
  have py := h.py n
  have f := mul_le_mul_of_nonneg_left e
    (by positivity : 0 ≤ (1+α n 0+α n 2+α n 1)/y n)
  rw [← mul_assoc,div_mul_cancel₀ _ py.ne'] at f
  exact f.trans b.le

theorem Track.constant {β : Fin 6 → ℝ} (r₀ : Physical d L hi β K₀) (h : Track a y α)
    (r : ∀ i : Fin 6, i < 3 → Tendsto (fun n => α n i / y n) atTop (𝓝 0)) :
    Tracks d L hi (fun _ => pack (driver r₀)) y α := by
  intro T _ η p
  filter_upwards [h.static d r T p] with n k
  have j (t : ℝ) (u : 0 < t) (v : y n*t ≤ T) :
      Match d L hi (fun _ => pack (driver r₀)) (α n) (y n) t η η := by
    obtain ⟨a,b⟩ := k t u v
    refine ⟨d.profile.data.total,(initial_mem r₀).1,(initial_mem r₀).2,
      a.congr (EventuallyEq.rfl.sub (EventuallyEq.symm d.profile.data.law)),?_⟩
    intro _ r i s
    apply b.swap.congr
    filter_upwards [launchReaction_fixed r₀ r i s,pack_ae (driver_mem r₀)] with z p q
    rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,p,q,driver,Pi.sub_apply,transport]
    ring
  exact ⟨0,le_rfl,0,le_rfl,by simpa using p.le,by simpa only [add_zero] using j,
    fun t u v => j t u v.2⟩
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
