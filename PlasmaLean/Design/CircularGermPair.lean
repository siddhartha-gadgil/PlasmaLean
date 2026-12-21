/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermSmall
public import PlasmaLean.Design.CircularGermIntersection

/-! # Simultaneous analytic traces on two separated Diophantine tori -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

def JointDrops (p : Poly) (R z S w : ℝ → ℝ → ℝ) (ι κ γ η : ℝ) :=
  ∃ r : ℝ, 0 < r ∧ ∃ s : ℝ, 0 < s ∧ ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Ioi 0 ∧
    Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1) ∧
    ∀ t ∈ T,
      (∃ x ∈ CoilControl.patch ι (2*γ) 1, Irrational x ∧
        Nonempty (AnalyticTrace (torusMap R z) (target p ∘ torusMap R z) t x r)) ∧
      (∃ y ∈ CoilControl.patch κ (2*η) 1, Irrational y ∧
        Nonempty (AnalyticTrace (torusMap S w) (target p ∘ torusMap S w) t y s))

theorem joint_drops {p : Poly} {R z S w : ℝ → ℝ → ℝ} {ι κ γ η : ℝ}
    (one : PressureDrops (torusMap R z) (target p ∘ torusMap R z) ι γ)
    (two : PressureDrops (torusMap S w) (target p ∘ torusMap S w) κ η) :
    JointDrops p R z S w ι κ γ η := by
  obtain ⟨r,pr,T,mt,pt,ht,a⟩ := one
  obtain ⟨s,ps,U,mu,_,hu,b⟩ := two
  exact ⟨r,pr,s,ps,T ∩ U,mt.inter mu,fun _ h => pt h.1,density_inter mt mu ht hu,
    fun t h => ⟨a t h.1,b t h.2⟩⟩

end PlasmaLean.Circular.Construction.Flow
