/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonGap

/-! # The interior lower bound applies to the same global stress comparison -/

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
namespace Comparison

open Bath.Burn Bath.Burn.Rel Rel.Mild
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Flight Flight.Species
open Pulse Cuts PhaseData
open Spatial Stress MeteredRun
open scoped NNReal

variable {τ b c perm ξ η k L T Λ t : ℝ} {w : Device τ b} {D : Set Space}
    {P : ℝ → Space ≃ₜ Space} {C δ ρ σ ε : ℝ}

namespace Bulk

variable {x : Rel.Kernel.Zone w.a c 1} {y : Rel.Kernel.Zone w.a c 0.9}
    {p : Parameters} {P₀ R N Q l M tol : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun w.v w.H x y perm p P₀ R N Q l s (fun i z => α i/z^3) w.W M Λ tol}

variable {U B₀ E₀ Z : ℝ}

theorem Joint.window (h : Joint w D ρ σ T ε η k C U L P)
    (ht : t ∈ Icc (0:ℝ) 10) {z : Space} (hz : z ∈ Dilation.back L ⁻¹' D) :
    ideal w L P t z = (field w L P t z,pressure P t z) := by
  classical
  obtain ⟨a,j,d,δ,b,m⟩ := h.interior
  obtain ⟨y,hy,rfl⟩ := (b.point a j m ht hz).1
  have u : Dilation.back L (P t y) ∈ Plasma w := w.v.dom.nested (d hz).1
  have f : Dilation.back L y ∈ Inner w := hy
  have i := congrArg Prod.fst (equilibrium_one f)
  have o := congrArg Prod.snd (equilibrium_one f)
  simp only [equilibrium] at i o
  rw [ideal,ite_eq_left u]
  simp only [field,pushField,Function.comp_apply,Homeomorph.symm_apply_apply,
    pressure,i,o]

theorem Joint.discrepancy (h : Joint w D ρ σ T ε η k C U (SI.light*Λ) P)
    (g : w.Protected r) (o : IsOpen D) (ht : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ z ∂volume.restrict (Dilation.back (SI.light*Λ) ⁻¹' D), ∀ X : Space, ‖X‖ = 1 →
      SI.light*Λ * |stressError r P t X X z| ∈
        Icc (512696.52288 * (1/16) * |k| * t) (512696.52288 * 240 * |k| * t) := by
  have m := o.measurableSet.preimage
    (show Measurable (Dilation.back (SI.light*Λ)) by unfold Dilation.back; fun_prop)
  filter_upwards [ae_restrict_mem m,Comparison.defect h.interior g o ht] with z hz j X hx
  simpa only [stressError,h.window ht hz,real_inner_self_eq_norm_sq,hx,one_pow,mul_one]
    using j X hx

end Bulk
end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
