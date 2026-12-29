/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleDuration
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyPulses

/-! # Volume and magnetic markings of a dilated radial solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

namespace Scale

open Stress Homology

variable {τ b : ℝ} (w : Device τ b) {ρ σ γ ε η a S T L e t s : ℝ} (pl : 0 < L)
    {P : ℝ → Space ≃ₜ Space}

variable {k : ℝ}

include pl in
theorem volume_scale {D : Set Space} (m : MeasurableSet D) :
    volume.real (Dilation.back L ⁻¹' D) = L^3 * volume.real D := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using
    Dilation.pull_volume pl m (fun _ => (1:ℝ))

theorem radial_time (k L t : ℝ) :
    Homology.a k (L⁻¹*t) = Homology.a (k/L) t := by
  rw [Homology.a,Homology.a,div_eq_mul_inv,mul_assoc]

def RadialTransform (L : ℝ) (P : ℝ → Space ≃ₜ Space) (k t : ℝ) :=
  let r := L * Homology.a k t
  ∀ μ u v : ℝ, 0 < μ →
    EmbeddedCurrentFreeTransform μ (pushField (P t) (w.v.field w.H ∘ Dilation.back L))
      {⟨r • w.pair.R,r • w.pair.z,w.u₁.ι,u⟩,
       ⟨r • w.pair.S,r • w.pair.w,w.u₂.ι,v⟩} 0 (1/3)

theorem radial_transform (h : Homology.Marked w P k (L⁻¹*t)) :
    RadialTransform w L (path pl P) (k/L) t := by
  intro μ u v p
  have j := dilate_transform (h μ u v p) pl
  simp only [radial_time,smul_smul] at j
  rw [show pushField (path pl P t) (w.v.field w.H ∘ Dilation.back L) =
    pushField (P (L⁻¹*t)) (w.v.field w.H) ∘ Dilation.back L from funext (push_path pl P _ t)]
  exact j

theorem radial_state (h : Homology.Pulse w ρ σ T ε η k P) (ht : t ∈ Icc 0 (L*T))
    {x : Space} (hx : x ∈ closure (Dilation.back L ⁻¹' core w.v.R w.v.z)) :
    let r := Homology.a (k/L) t
    path pl P t x = r • x ∧ density (path pl P t) (path pl P t x) = r⁻¹ ^ 3 ∧
      pushField (path pl P t) (w.v.F ∘ Dilation.back L) (path pl P t x) =
        r⁻¹ ^ 2 • w.v.F (Dilation.back L x) := by
  rw [closure_pull pl] at hx
  obtain ⟨p,d,b⟩ := h.dilation _ (pulse_time pl T ht) _ hx
  dsimp only
  rw [push_path,density_path,back_point,b,d,path_apply,p,radial_time,
    smul_comm L,show L • Dilation.back L x = x from smul_inv_smul₀ pl.ne' _]
  exact ⟨rfl,rfl,rfl⟩

end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
