/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphPulseTime

/-! # Simultaneous particle and energy retention on nested cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.InteriorSeed

open CoilControl SmoothBoundary
open scoped Classical

variable {p : Poly} (s : InteriorSeed p)

open Liouville PlasmaLean.Design.ShapedWallSheet

/-- Both cells lie strictly inside the high-pressure core. The field multiplier
also multiplies the physical winding currents. -/
def PulsePair (o : InteriorSeed p) (B : Space → Space) (U : Set Space) : Prop :=
  ∃ R z S w, s.RealizedTorus B R z ∧ o.RealizedTorus B S w ∧
    Disjoint (range (torusMap R z)) (range (torusMap S w)) ∧
    range (torusMap R z) ⊆ U ∧ range (torusMap S w) ⊆ U ∧
    closure (core R z) ⊆ core S w ∧ range (torusMap R z) ⊆ core S w ∧
    core R z ⊂ core S w ∧ closure (core S w) ⊆ U ∧
    (∀ μ φ ψ : ℝ, 0 < μ →
      EmbeddedCurrentFreeTransform μ B {⟨R,z,s.ι,φ⟩,⟨S,w,o.ι,ψ⟩} 0 (1/3)) ∧
    ∃ e₀ e₁ e₂ : ℝ, 0 < e₀ ∧ e₀ < e₁ ∧ e₁ < e₂ ∧ e₂ < 1 ∧
      ConfiningCore B R z e₀ e₁ ∧ ConfiningCore B S w e₁ e₂ ∧
      ThermalExit B (core R z) ∧ ThermalExit B (shell R z S w) ∧
      ∀ {ι : Type} [Finite ι] (a β : ι → ℝ) (δ : ℝ),
        (∀ i, a i ≠ 0) → (∀ i, 0 < β i) → 0 < δ →
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, 0 < L ∧
          (∀ μ φ ψ : ℝ, 0 < μ →
            EmbeddedCurrentFreeTransform μ (L • B) {⟨R,z,s.ι,φ⟩,⟨S,w,o.ι,ψ⟩} 0 (1/3)) ∧
          ∀ i, ExitBelow (L • B) (core R z) (a i) (β i) 1 (c*L) δ ∧
            ExitBelow (L • B) (shell R z S w) (a i) (β i) 1 (c*L) δ

theorem ThermalPair.pulse {s o : InteriorSeed p} {B : Space → Space} {U : Set Space}
    (h : s.ThermalPair o B U) : s.PulsePair o B U := by
  obtain ⟨R,z,S,w,i,j,dis,ins,out,nest,inner,proper,cl,curr,e₀,e₁,e₂,p₀,lt₁,lt₂,unit,
    first,second,inside,between⟩ := h
  refine ⟨R,z,S,w,i,j,dis,ins,out,nest,inner,proper,cl,curr,e₀,e₁,e₂,p₀,lt₁,lt₂,unit,
    first,second,inside,between,?_⟩
  intro ι inst a β δ ha hb pd
  let cells : ι × Bool → Set Space := fun k => if k.2 then core R z else shell R z S w
  have exits (k) : ThermalExit B (cells k) := by
    unfold cells
    split
    · exact inside
    · exact between
  obtain ⟨c,pc,go⟩ := linear_exit (a := a ∘ Prod.fst) (β := β ∘ Prod.fst) exits
    (fun _ => ha _) (fun _ => hb _) pd
  refine ⟨c,pc,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),go] with L pl ok
  exact ⟨pl,fun μ φ ψ pm => embeddedCurrentFreeTransform_smul_zero pl (curr μ φ ψ pm),
    fun k => ⟨ok (k,true),ok (k,false)⟩⟩

end Persist.InteriorSeed
end PlasmaLean.Circular.Construction.Flow
