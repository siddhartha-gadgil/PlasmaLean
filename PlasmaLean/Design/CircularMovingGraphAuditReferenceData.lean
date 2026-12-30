/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditStraight

/-! # Choice order and common data of the two reference interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl

namespace ReferenceAudit

/-- Data fixed before permeability, pressures, current ceiling and amplitude. -/
structure Basis (P : Poly) (S w : ℝ → ℝ → ℝ) (κ η : ℝ) : Prop where
  harmonic : IsHarmonic P
  fits : Seed.Fits P
  vacuum : VacuumField domain (target P)
  torus : IrrationalTorus P S w κ
  analytic : AnalyticOnNhd ℝ (torusMap S w) univ
  small : SmallInterior P
  tube : ∃ a : ℝ, 0 < a ∧ {x | infDist x mirrorAxis < a} ⊆ core S w
  centered : Solid.Centered S w
  inside : ∀ x ∈ closure (core S w), infDist x mirrorAxis < 1
  regular : closure (core S w) ⊆ domain
  positive : 0 < η
  diophantine : ∀ j : ℕ, 0 < j → ∀ k : ℤ, η/(j:ℝ) ≤ |j*κ-k|
  sectionData : SectionData P S w κ

/-- Once the data of the inner interface are chosen, they remain fixed when
the outer interface is brought arbitrarily close to the inner one. -/
structure Inner (P : Poly) (S w : ℝ → ℝ → ℝ) (κ l μ p q τ I : ℝ)
    (i : CurvedFace) (U : Set Space) : Prop where
  positive : 0 < l
  base : i.X = target P
  axis : ∀ t, ‖(l • i.X) (circle t)‖ = l*(2-cos t)
  surface : range i.toTestFace.map = range (torusMap S w)
  region : core i.R i.z = core S w
  outward : i.Outward (core i.R i.z)
  centered : Solid.Centered i.R i.z
  collar : IsOpen U ∧ range i.toTestFace.map ⊆ U
  first : VacuumField domain (l • i.X)
  middle : VacuumField U (l • i.Y)
  inside : Straight S w (l • i.X) κ
  outside : Straight i.R i.z (l • i.Y) i.ω
  bound : 0 < |I| ∧ |I| < τ
  sign : 0 < κ * I
  zero : ZeroPeriod (torusMap S w) (l • i.X)
  period : ∀ φ, meridional i.toTestFace.map (l • i.Y) φ = μ*I
  frame : Frame i l
  jump : i.BaseJump l μ p q

/-- The middle field has the same signed period on both positive meridians. -/
structure Outer (l μ p q τ I : ℝ) (i o : CurvedFace) (U V D : Set Space) : Prop where
  stack : ReferenceStack i o l μ p q domain V D
  interiorData : ReferenceInterior i o l μ τ
  middle : V ⊆ U
  shell : closure (core o.R o.z) \ core i.R i.z ⊆ V
  centered : Solid.Centered o.R o.z
  collar : IsOpen D ∧ range o.toTestFace.map ⊆ D
  inside : ∃ (A c : ℝ → ℝ → ℝ) (x : ℝ),
    range o.toTestFace.map = range (torusMap A c) ∧
    Straight A c (l • i.Y) x ∧
    (∀ φ, meridional (torusMap A c) (l • i.Y) φ = μ*I) ∧
    ZeroPeriod (torusMap A c) (l • o.Y)
  outside : Straight o.R o.z (l • o.Y) o.ω
  frame : Frame o l
  jump : o.BaseJump l μ q 0

/-- The neighbourhood is chosen after the first field, its collar, the current
and the amplitude have all been fixed. -/
def Returns (l μ p q τ I : ℝ) (i : CurvedFace) (U : Set Space) : Prop :=
  ∀ N : Set Space, range i.toTestFace.map ⊆ interior N → ∀ σ : ℝ, 0 < σ →
    ∃ (o : CurvedFace) (V D : Set Space),
      Outer l μ p q τ I i o U V D ∧ CoerciveShells i p q μ l o D σ ∧
      closure (core o.R o.z) \ core i.R i.z ⊆ N

/-- One amplitude and one inner face serve every neighbourhood. -/
def Launches (P : Poly) (S w : ℝ → ℝ → ℝ) (κ : ℝ) : Prop :=
  ∀ μ p q τ M : ℝ, 0 < μ → q < p → 0 < q → 0 < τ →
    ∃ (l I : ℝ) (i : CurvedFace) (U : Set Space), M < l ∧
      Inner P S w κ l μ p q τ I i U ∧ Returns l μ p q τ I i U

end ReferenceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
