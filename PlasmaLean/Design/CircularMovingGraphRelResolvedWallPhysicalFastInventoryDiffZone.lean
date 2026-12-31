/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryDiffRate

/-! # Strict positivity of the radial diffusion moment in a burning cell -/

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


namespace Inventory
open scoped Pointwise
open WallDiffusion

variable {A D : Set Space} {i : Fin 4} {t K : ℝ}

variable {a : Preparation} {N : ℝ}

/-- Both fuel populations, electrons and thermal ash are present after one second. -/
theorem thermal_stock (z : Zone a c N) (i : Fin 4) (ht : t ∈ Icc (1:ℝ) 10) :
    0 < (speciesLaw z i.castSucc.castSucc t).real univ := by
  have j : t ∈ Icc (0:ℝ) 10 := ⟨zero_le_one.trans ht.1,ht.2⟩
  rw [Operation.population z j i]
  obtain ⟨d,tr,s,e⟩ := z.particle_counts j
  have lo := z.burn_floor j
  have hi := z.burn_cap j
  have f := z.transfer_scaled j
  change 3 * z.s.fast t ≤ 0.00652*N at f
  have u := (z.emissions j).1
  change (z.helium t).real univ + (z.s.burn t - z.s.fast t) = z.s.burn t at u
  have mn := mul_le_mul z.density.1 ht.1 zero_le_one
    (le_trans (by norm_num : (0:ℝ) ≤ 0.9) z.density.1)
  have mx := mul_le_mul z.density.2 ht.2 j.1 zero_le_one
  fin_cases i
  · change 0 < (z.deuterons t).real univ
    linarith only [d,hi,mx]
  · change 0 < (z.tritons t).real univ
    linarith only [tr,hi,mx]
  · change 0 < (z.electrons j).real univ
    linarith only [e]
  change 0 < (z.slow t).real univ
  linarith only [u,s,f,lo,mn,z.density.2]

theorem zone_pos (z : Zone a c N) (i : Fin 4) (ht : t ∈ Icc (1:ℝ) 10) :
    0 < ∫ p : Space, value (inventory z).profile t (i.castSucc.castSucc,p) *
        diffusivity i p := by
  have u : t ∈ Icc (0:ℝ) 10 := ⟨zero_le_one.trans ht.1,ht.2⟩
  let j := i.castSucc.castSucc
  let P := inventory z j
  have b : 0 < N := lt_of_lt_of_le (by norm_num) z.density.1
  have e := P.eval t u (fun _ => 1) measurable_const
  rw [integral_const,smul_eq_mul,mul_one] at e
  change 0 < ∫ p, N * P.f t p * diffusivity i p
  have ns : ∀ᵐ p : Space, 0 ≤ N * P.f t p * diffusivity i p :=
    ae_of_all _ fun p => mul_nonneg (mul_nonneg b.le (P.nonneg t u p)) (diffusivity_nonneg i p)
  have I : Integrable (fun p => N * P.f t p * diffusivity i p) :=
    (((P.smooth_at t).continuous.const_mul N).mul (diff_cont i)).integrable_of_hasCompactSupport
      ((P.compact_at t).mul_left (f:=fun _ => N)).mul_right
  by_contra! q
  have h := (integral_eq_zero_iff_of_nonneg_ae ns I).mp
    (le_antisymm q (integral_nonneg_of_ae ns))
  have g : ∀ᵐ p : Space, p ≠ 0 := by simp [ae_iff]
  have w : (fun p => P.f t p * 1) =ᵐ[volume] (fun _ => 0) := by
    filter_upwards [h,g] with p a n
    rw [mul_one]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp a).resolve_right (diff_pos i n).ne')).resolve_left b.ne'
  rw [integral_congr_ae w,integral_zero] at e
  exact (thermal_stock z i ht).ne e

end Inventory

end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
