/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterSurfaceWork

/-! # Boundary work extracted from weak momentum without a shell ansatz -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace Affine

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


include u

theorem shell_work (a : MotionOn v W m I) (ht : t ∈ I)
    (w : Momentum v W μ p q ρ σ γ m t Y)
    (c : ContDiff ℝ 1 X) (g : ContDiff ℝ 1 Z) (f : EqOn Z 0 Wᶜ)
    (e : EqOn X (Z ∘ m.shell t) (range (Forms.torusMap v.S v.w))) :
    (∫ y in m.gap t '' (W \ core v.S v.w), first Z Y 0 y) =
      movedFlux Ψ o (surfaceVector v.G m.shell μ q γ t X) := by
  let K := range (Forms.torusMap v.S v.w)
  let L := ∫ y in m.gap t '' (W \ core v.S v.w), first Z Y 0 y
  have j : K ⊆ (closure (core v.R v.z))ᶜ :=
    fun _ hx i => pathComponentIn_subset (v.nested i) hx
  obtain ⟨χ,l⟩ := thin v.dom.outer.periodicTorus.isCompact_range_torusMap j (range_nonempty _)
  obtain ⟨V,k,b⟩ := vector_lift (middle_side u) a.shell (a.shellPos _ ht) c μ q γ
  have r : movedFlux Ψ o V = movedFlux Ψ o (surfaceVector v.G m.shell μ q γ t X) := by
    apply flux_eq u.reg
    rw [u.last]
    exact fun _ hx => b (((shell_face v.dom.oi v.dom.oo v.nested).subset
      ((Faces.last u).subset hx)).1)
  rw [← r]
  apply sub_eq_zero.mp
  have n := graph_range_null (v.dom.outer.contDiff_torusMap.differentiable (by norm_num))
  have q₀ := l.limit n (residual_int (γ:=γ) u a ht c k σ)
  have p : Tendsto (fun _ : ℕ => L - movedFlux Ψ o V) atTop (𝓝 0) := by
    have q₁ := q₀.neg
    rw [neg_zero] at q₁
    apply q₁.congr'
    apply Eventually.of_forall
    intro i
    have d : EqOn (χ i • X) 0 (closure (core v.R v.z)) := by
      intro x hx
      simp only [Pi.smul_apply',l.inner i hx,Pi.zero_apply,zero_smul]
    have h : EqOn (χ i • X) (Z ∘ m.shell t) K := by
      intro x hx
      rw [Pi.smul_apply',l.outer i hx,Pi.one_apply,one_smul,e hx]
    have y := material_test u a ht w ((l.regular i).smul c) d g f h
    rw [cutoff_work u a ht c k b σ (l.regular i) (l.inner i) (l.outer i)] at y
    unfold L
    linarith only [y]
  exact tendsto_nhds_unique tendsto_const_nhds p

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
