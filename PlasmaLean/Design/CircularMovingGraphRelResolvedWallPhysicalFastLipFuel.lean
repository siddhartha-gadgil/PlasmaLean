/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastLipTime
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastLipAverage

/-! # Bounded momentum variation of both fuel populations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

namespace Momentum
open Isotropic
variable {ι E F G : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G]

open Rel.Kernel.Local Rel.Transfer Isotropic
open Rel.Kernel.Local.Reaction (Parameters species_ae)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Pulse.Exterior
variable {b : Calibrated} {s : Sensors} {P : Parameters} {Q : ℝ}
    {u : ι → Fin 6 → Space → ℝ} {V : ι → ℝ → Cell}
    (r : ∀ i, Track b s P Q (u i) (V i))
    (seed : ∀ j : Fin 6, FamilyBound (fun i (_ : ℝ) => u i j))

theorem gated (s : Sensors) (b : Calibrated) (V : ι → ℝ → Cell) :
    FamilyBound (fun i t (_ : Space) => (s.theta b).value t (V i t)) :=
  FamilyBound.scalar (C:=1) fun i t _ => by
    obtain ⟨a,h⟩ := (s.theta b).bound t (V i t)
    exact (Real.norm_of_nonneg a).trans_le h

include r in
theorem thermal {K : Space × Space → ℝ} (c : ContDiff ℝ 1 K)
    (f : HasCompactSupport K) (j : Fin 6) :
    FamilyBound (fun i => attenuation b s (V i) K j) := by
  apply (gated s b V).mul
  let g := fun i t y => V i t (j,y)
  let X := fun (_ : ι) (_ : ℝ) => K
  let A := closedBall (0:Space) Q
  have u : IsCompact A := isCompact_closedBall _ _

  have k : FamilyBound X := FamilyBound.of_smooth c
  have l (i) (t) (ht : t ∈ Icc (0:ℝ) 10) :
      ∀ᵐ y ∂volume, ‖g i t y‖ ≤ s.v.M := by
    filter_upwards [species_ae ((r i).box t ht) j] with y h
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  have d (i) (t) (_ : t ∈ Icc (0:ℝ) 10) (x : Space) :
      IntegrableOn (fun y => X i t (x,y) * g i t y) A volume := by
    obtain ⟨C,p⟩ := f.exists_bound_of_continuous c.continuous
    have z := moment_int (Isotropic.slot j (V i t)) x c.continuous p
    refine (z.congr ?_).integrableOn
    filter_upwards [Isotropic.slot_ae j (V i t)] with y h
    rw [smul_eq_mul,h,mul_comm]
  intro R
  obtain ⟨C,p,w⟩ := k.average u s.v.mp l d R
  refine ⟨C,p,?_⟩
  intro i t ht x hx
  have eq (x : Space) : Local.hazard volume K (g i t) x =
      ∫ y in A, X i t (x,y) * g i t y := by
    unfold Local.hazard
    exact (setIntegral_eq_integral_of_ae_compl_eq_zero (by
      filter_upwards [species_ae ((r i).cap t ht) j] with y j h
      rw [show g i t y = 0 from j h,mul_zero])).symm
  simpa only [← eq] using w i t ht x hx

include r seed in
theorem deuterium :
    FamilyBound (fun i => dPath b s P (u i) (V i)) := by
  exact FamilyBound.linear_law
    (FamilyBound.of_smooth (f:=fun _ : Space => (0:ℝ)) contDiff_const)
    (thermal r (scaled_smooth P) (scaled_compact P) 1)
    (seed 0) (fun _ => Isotropic.Regular.zero)
    (fun i => d_regular (r i).cont b s P)

include r seed in
theorem tritium :
    FamilyBound (fun i => tPath b s P (u i) (V i)) := by
  exact FamilyBound.linear_law
    (FamilyBound.of_smooth (f:=fun _ : Space => (0:ℝ)) contDiff_const)
    (thermal r ((scaled_smooth P).comp (contDiff_snd.prodMk contDiff_fst))
      ((scaled_compact P).comp_homeomorph (Homeomorph.prodComm _ _)) 0)
    (seed 1) (fun _ => Isotropic.Regular.zero)
    (fun i => t_regular (r i).cont b s P)

end Momentum

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
