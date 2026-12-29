/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinFamily
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinCount

/-! # Exact field range from a common physical tube -/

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
open scoped ContDiff ENNReal


namespace Conduction

open Bath.Burn.Rel.Einstein Grey

open Axis
variable {τ b ε ρ Λ M : ℝ} {d : Device τ b} {G : Space → ℝ}

/-- The reference set of squared SI field strengths in the outer
tube, with no auxiliary extension away from the plasma. -/
def levels (d : Device τ b) (ε ρ : ℝ) : Set ℝ :=
  (fun x => ‖magneticUnit ε • d.v.field d.H x‖^2) '' thickening ρ mirrorAxis

def bottom (d : Device τ b) (ε ρ : ℝ) := sInf (levels d ε ρ)
def peak (d : Device τ b) (ε ρ : ℝ) := sSup (levels d ε ρ)

namespace MagneticEnvelope

variable (e : MagneticEnvelope d ε ρ Λ M G)
include e

theorem image : G '' axisTube ρ Λ = levels d ε ρ := by
  have p := mul_pos light_pos e.cone.outer.scale
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨Dilation.back (SI.light*Λ) z,hz,(e.onTube _ hz).symm⟩
  rintro _ ⟨z,hz,rfl⟩
  have v : Dilation.back (SI.light*Λ) ((SI.light*Λ) • z) = z :=
    inv_smul_smul₀ p.ne' _
  have u : (SI.light*Λ) • z ∈ axisTube ρ Λ :=
    show Dilation.back (SI.light*Λ) _ ∈ _ from v.symm ▸ hz
  exact ⟨_,u,(e.onTube _ u).trans (by rw [v])⟩

theorem bounds : 4 ≤ bottom d ε ρ ∧ bottom d ε ρ ≤ peak d ε ρ ∧ peak d ε ρ ≤ M := by
  have n : (levels d ε ρ).Nonempty := by
    rw [← e.image]
    exact Nonempty.image _ ⟨_,axis_mem e.cone.outer.radius e.cone.outer.scale⟩
  have l : 4 ∈ lowerBounds (levels d ε ρ) := by
    rw [← e.image]
    rintro _ ⟨x,_,rfl⟩
    exact e.lower x
  have u : M ∈ upperBounds (levels d ε ρ) := by
    rw [← e.image]
    rintro _ ⟨x,_,rfl⟩
    exact e.upper x
  obtain ⟨z,hz⟩ := n
  exact ⟨le_csInf ⟨z,hz⟩ l,(csInf_le ⟨4,l⟩ hz).trans (le_csSup ⟨M,u⟩ hz),csSup_le ⟨z,hz⟩ u⟩

theorem extrema {x : Space} (hx : x ∈ axisTube ρ Λ) :
    G x ∈ Icc (bottom d ε ρ) (peak d ε ρ) := by
  unfold bottom peak
  rw [← e.image]
  have u := mem_image_of_mem G hx
  exact ⟨csInf_le ⟨4,by rintro _ ⟨z,_,rfl⟩; exact e.lower z⟩ u,
    le_csSup ⟨M,by rintro _ ⟨z,_,rfl⟩; exact e.upper z⟩ u⟩

theorem trimmed : MagneticEnvelope d ε ρ Λ (peak d ε ρ) (fun x => min (G x) (peak d ε ρ)) := by
  refine ⟨e.cone,e.continuous.min continuous_const,
    fun z => le_min (e.lower z) (e.bounds.1.trans e.bounds.2.1),
    fun _ => min_le_right _ _,?_⟩
  intro z hz
  exact (min_eq_left (e.extrema hz).2).trans (e.onTube _ hz)

theorem detected {c : ℝ} {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)
    (h : r.Undisturbed) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) :
    (fun z => ‖r.system.B t z‖^2) '' axisTube ρ Λ = levels d ε ρ := by
  rw [← e.image]
  exact Set.EqOn.image_eq fun z hz => (e.agrees r h _ ht z hz).symm

end MagneticEnvelope

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
