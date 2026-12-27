/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphPulseSpace
public import PlasmaLean.Design.CircularMovingGraphPulseMounts
public import PlasmaLean.Design.CircularThermalExit
public import PlasmaLean.Design.ShapedWallSheet

/-! # Coil and plasma dilation with fixed pressure values -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric


open Stress CoilControl Liouville
open scoped RealInnerProductSpace



def SpatialFamily {N : ℕ} (m : Fin N → Mount) (ρ μ : ℝ) (amps : Fin N → ℝ)
    (K : Set Space) (P : Space → ℝ) (B : Space → Space) :=
  ∀ L : ℝ, ∀ pl : 0 < L,
    let M := fun i => (m i).dilate pl
    let S := (fun x => L • x) '' K
    let I := fun i => L * amps i
    let C := ⋃ i, (M i).tube (L*ρ)
    let J := totalCurrent M (L*ρ) I
    (∀ i, LoopOK S (M i).line) ∧ (∀ i, (M i).Clear S (L*ρ)) ∧
    Pairwise (fun i j => Disjoint ((M i).tube (L*ρ)) ((M j).tube (L*ρ))) ∧
    (∀ i, (∫ p in closedBall (0 : DiskPoint) (L*ρ), (M i).density (L*ρ) (I i) p) = I i) ∧
    I ≠ 0 ∧ totalCurrent M (L*ρ) I ≠ 0 ∧
    0 < volume (Function.support (totalCurrent M (L*ρ) I)) ∧
    BoundedWinding μ (totalCurrent M (L*ρ) I) ∧
    (⋃ i, (M i).tube (L*ρ)) = (fun x => L • x) '' (⋃ i, (m i).tube ρ) ∧
    totalCurrent M (L*ρ) I = (fun x => L⁻¹ • totalCurrent m ρ amps (L⁻¹ • x)) ∧
    IsCompact C ∧ S ⊆ Cᶜ ∧ (∀ x ∉ C, J x = 0) ∧ VacuumField Cᶜ (volumeField μ J) ∧
    (∀ x, volumeField μ J x = volumeField μ (totalCurrent m ρ amps) (L⁻¹ • x)) ∧
    Equilibrium Cᶜ μ (fun x => P (L⁻¹ • x)) (fun x => B (L⁻¹ • x))

theorem spatial_family {N : ℕ} {m : Fin N → Mount} {ρ μ : ℝ} {amps : Fin N → ℝ}
    {K : Set Space} {P : Space → ℝ} {B : Space → Space}
    (pr : 0 < ρ) (ok : ∀ i, LoopOK K (m i).line) (clear : ∀ i, (m i).Clear K ρ)
    (sep : Pairwise (fun i j => Disjoint ((m i).tube ρ) ((m j).tube ρ)))
    (nz : amps ≠ 0) (pv : 0 < volume (Function.support (totalCurrent m ρ amps)))
    (eq : Equilibrium (⋃ i, (m i).tube ρ)ᶜ μ P B) :
    SpatialFamily m ρ μ amps K P B := by
  intro L pl M S I C J
  obtain ⟨loop,free,dis,cuts,nonzero,jnz,pos,bd,un,cur⟩ :=
    mounts_dilate m pl pr ok clear sep nz pv μ
  obtain ⟨cp,sub,off,vac,_⟩ := finite_vacuum (μ := μ) loop free I
  refine ⟨loop,free,dis,cuts,nonzero,jnz,pos,bd,un,cur,cp,sub,off,vac,?_,?_⟩
  · intro x
    rw [show J = _ from cur]
    exact dilate_volume μ pl _ _
  · let E : Space ≃ₜ Space := Homeomorph.smul (isUnit_iff_ne_zero.mpr pl.ne').unit
    have e : E '' (⋃ i, (m i).tube ρ)ᶜ = Cᶜ := by
      rw [Set.image_compl_eq E.bijective]
      exact congrArg (fun A : Set Space => Aᶜ) un.symm
    rw [← e]
    exact dilate_equilibrium pl eq

end Persist
end PlasmaLean.Circular.Construction.Flow
