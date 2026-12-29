/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditHeights

/-! # Physical displacements and both L² normal height maps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

/-- Physical normal displacements recorded in the original labels.
The sign convention is that of movedNormal, inward on the core. -/
structure Labels where
  f : s.V →L[ℝ] Surface
  g : s.V →L[ℝ] Surface
  inner : ∀ a, f (s.i a) = surface (labels a u.reg u.ref.oo).1.continuous
  outer : ∀ a, g (s.i a) = surface (labels a u.reg u.ref.oo).2.2.1.continuous

theorem labels_exist (m : 0 < μ) (g : 0 < γ) : Nonempty (Labels u s) := by
  obtain ⟨F,h⟩ := extend_surface u s m g i height₁
    (fun a => (labels a u.reg u.ref.oo).1) (fun a => (labels a u.reg u.ref.oo).2.1)
    (fun a => le_add_of_nonneg_right (o.loadHalf_nonneg _))
  obtain ⟨G,k⟩ := extend_surface u s m g o height₂
    (fun a => (labels a u.reg u.ref.oo).2.2.1) (fun a => (labels a u.reg u.ref.oo).2.2.2)
    (fun a => le_add_of_nonneg_left (i.loadHalf_nonneg _))
  exact ⟨F,G,h,k⟩

def coreField (v : TraceVacuum l j A B G F) (ρ : ℝ) :
    Dilation.KineticSpace v →L[ℝ] ShellL2 (Core v) :=
  (√ρ)⁻¹ • WithLp.fstL 2 ℝ _ _

def shellField (v : TraceVacuum l j A B G F) (σ : ℝ) :
    Dilation.KineticSpace v →L[ℝ] ShellL2 (Middle v) :=
  (√σ)⁻¹ • WithLp.sndL 2 ℝ _ _

theorem core_mass (hr : 0 < ρ) (a : Motion i o Ψ) :
    coreField v ρ (mass i o Ψ v ρ σ a) = plasmaX i o Ψ v a :=
  inv_smul_smul₀ (Real.sqrt_pos.mpr hr).ne' _

theorem shell_mass (hs : 0 < σ) (a : Motion i o Ψ) :
    shellField v σ (mass i o Ψ v ρ σ a) = plasmaY i o Ψ v a :=
  inv_smul_smul₀ (Real.sqrt_pos.mpr hs).ne' _

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
