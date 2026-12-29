/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyTori
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyLimitState

/-! # The marked tori and the energy of the expanding core -/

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

open Material WallVacuum Interior
namespace Homology

open Drift

open Stress Hyperbolic

variable {τ b : ℝ} (w : Device τ b) {ρ σ ε η k L T t s : ℝ} {φ : Space → ℝ}
    {P : ℝ → Space ≃ₜ Space}

def Marked (P : ℝ → Space ≃ₜ Space) (k t : ℝ) :=
  ∀ μ r s : ℝ, 0 < μ →
    EmbeddedCurrentFreeTransform μ (pushField (P t) (w.v.field w.H))
      {⟨a k t • w.pair.R,a k t • w.pair.z,w.u₁.ι,r⟩,
       ⟨a k t • w.pair.S,a k t • w.pair.w,w.u₂.ι,s⟩} 0 (1/3)

theorem marked (h : Slice φ k P t)
    (d : Cut φ (core w.v.R w.v.z) (core w.v.S w.v.w)) : Marked w P k t := by
  intro μ r s p
  have b := h.current d (w.pair.current μ r s p)
  have e := b (by
    intro y hy
    rcases mem_insert_iff.mp hy with rfl|j
    · exact w.pair.first
    rw [mem_singleton_iff.mp j]
    exact w.pair.second)
  rw [image_insert_eq,image_singleton] at e
  exact e

theorem core_speed {D E : Set Space} (pt : 0 < T) (d : Cut φ D E)
    (h : ∀ t ∈ Icc 0 T, Slice φ k P t) (ht : t ∈ Icc 0 T) {x : Space} (hx : x ∈ D) :
    Material.velocity P t x = k • x := by
  have z : HasDerivAt (fun s => a k s • x) (k • x) t :=
    (a_rate k t).smul_const x
  have f (s) (hs : s ∈ Icc 0 T) : P s x = a k s • x :=
    ((h s hs).core_state d (subset_closure hx) 0).1
  have w := z.hasDerivWithinAt (s:=Icc 0 T) |>.congr f (f t ht)
  have u := uniqueDiffOn_Icc pt t ht
  exact ((rate_R (h t ht).regular t x).hasDerivWithinAt.derivWithin u).symm.trans (w.derivWithin u)

def cost (ρ k : ℝ) :=
  ∫ x in core w.v.R w.v.z, pulsePermeability*ρ*‖k • x‖^2

theorem core_cost (pt : 0 < T) (d : Cut φ (core w.v.R w.v.z) (core w.v.S w.v.w))
    (h : ∀ t ∈ Icc 0 T, Slice φ k P t) (ht : t ∈ Icc 0 T) :
    kinetic (core w.v.R w.v.z) P pulsePermeability ρ t = cost w ρ k :=
  setIntegral_congr_fun w.v.dom.oi.measurableSet
    (fun _ hx => congrArg (fun v => pulsePermeability*ρ*‖v‖^2) (core_speed pt d h ht hx))

end Homology
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
