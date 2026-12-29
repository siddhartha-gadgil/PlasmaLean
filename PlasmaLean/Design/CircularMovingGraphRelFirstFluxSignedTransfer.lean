/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxBothFaces

/-! # Charge and kinetic energy transported per unit physical area -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

variable {τ β c ε : ℝ} {d : Device τ β}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ)
variable {k δ area : ℝ} {i : Fin 6} {w : Space → ℝ}

def netCharge (k area : ℝ) (D : Set Space) (t : ℝ) :=
  1.602176634e-19 * ∑ i, charges 1 i * perArea r k area D i (fun _ => 1) t

def netEnergy (k area : ℝ) (D : Set Space) (t : ℝ) :=
  Fusion.keV * ∑ i, perArea r k area D i (shellK (masses i)) t

variable {r}

theorem FaceLaw.charge_slope (h : FaceLaw r k area δ D) :
    HasDerivWithinAt (netCharge r k area D) (charge x k δ) (Ici 0) 0 := by
  have j (i : Fin 6) := (h.slope i (fun _ => 1) (fun _ _ => rfl) contDiff_const).const_mul
    (charges 1 i)
  have a := (HasDerivWithinAt.fun_sum (u:=Finset.univ) (fun i _ => j i)).const_mul
    (1.602176634e-19:ℝ)
  have e : charge x k δ = (1.602176634e-19:ℝ) *
      ∑ i, charges 1 i * (10^20*SI.light*δ/k * (moment x i (fun _ => 1) / 4)) := by
    rw [charge,Conduction.carrierSI,Finset.mul_sum,Finset.sum_div,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [e]
  exact a

theorem FaceLaw.energy_slope (h : FaceLaw r k area δ D) :
    HasDerivWithinAt (netEnergy r k area D) (kinetic x k δ) (Ici 0) 0 := by
  have j (i : Fin 6) := h.slope i (shellK (masses i))
    (fun e y => by simp only [shellK,e.norm_map]) (shellK_smooth (masses_pos i))
  have a := (HasDerivWithinAt.fun_sum (u:=Finset.univ) (fun i _ => j i)).const_mul Fusion.keV
  have e : kinetic x k δ = Fusion.keV *
      ∑ i, 10^20*SI.light*δ/k * (moment x i (shellK (masses i)) / 4) := by
    rw [kinetic,Finset.mul_sum,Finset.sum_div,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [e]
  exact a

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
