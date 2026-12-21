/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellDefect

/-! # Arbitrarily small second-interface errors on genuine shells -/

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

open PhaseData Stress
variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c ω : ℝ} {S : Set Plane}
  {Y : ℝ → Plane} (d : SectionWitness F R z ι)

def ApproxFamily (U : Set Space) (W : Space → Space) (t : ℝ) (V : Set Space) (B : Space → Space) (L Ω b : ℝ) :=
  ∀ ξ : ℝ, 0 < ξ → ∃ γ : ℝ, 0 < γ ∧ ∃ᶠ ω in 𝓝 Ω, ω ≠ Ω ∧ ω/(2*π) ∈ CoilControl.retained γ 6 ∧
    ∃ Z : ℝ → Plane, ShellControl d V B Z ω ∧ SweptTorus V B Z ω d.k ∧
      Disjoint (sweepRange B Z ω d.k) (closure (core R z)) ∧
      Defect U B W L t ξ (sweptMap B Z ω d.k) ∧
      let K := sweptMap B Z ω d.k
      (∀ φ, meridional K (L • B) φ = L*(2*π*b)) ∧
      Nonempty (MarkedSeed K (B ∘ K) (d.k-ω/(2*π)) b)

theorem approximate_family {U : Set Space} {W : Space → Space} {L Ω b t : ℝ}
    (i : EmbeddedTorus R z) (vb : VacuumField V B) (vw : VacuumField U W)
    (su : range (torusMap R z) ⊆ U)
    (tan : ∀ q, ∃ v, fderiv ℝ (torusMap R z) q v = W (torusMap R z q))
    (jump : ∀ x ∈ range (torusMap R z), ‖L • W x‖^2 = ‖L • B x‖^2 + t)
    (fam : MarkedFamily d V B L Ω b) : ApproxFamily d U W t V B L Ω b := by
  obtain ⟨C,sw,eq,get⟩ := fam
  intro ε pe
  have j : EmbeddedTorus (sweepR B C Ω d.k) (sweepZ B C Ω d.k) := sw.2.2.2.2.1
  have e : range (torusMap (sweepR B C Ω d.k) (sweepZ B C Ω d.k)) =
      range (torusMap R z) := eq
  obtain ⟨δ,pd,go⟩ := defect_move j vb vw sw.2.2.2.2.2.2 (e.subset.trans su)
    (transfer_tangent i j e.symm tan) (fun x hx => jump x (e.subset hx)) pe
  obtain ⟨γ,pg,fr⟩ := get δ pd
  refine ⟨γ,pg,fr.mono ?_⟩
  rintro ω ⟨ne,freq,Z,sh,tor,out,m,mer,seed⟩
  exact ⟨ne,freq,Z,sh,tor,out,go m,mer,seed⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
