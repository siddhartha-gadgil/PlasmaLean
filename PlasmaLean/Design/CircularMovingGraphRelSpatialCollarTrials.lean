/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialCollarArea

/-! # Energy control on the full family of measured ten-second runs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

namespace CollarEnergy

variable {τ b c : ℝ} (d : Device τ b) (x : Zone d.a c 1) (y : Zone d.a c 0.9)
    (ε : ℝ) (P : Parameters) (P₀ R N Q : ℝ)

/-- The sensor and scale quantifiers from the operating theorem, with
the kinetic parameters still visible. -/
def Trials (B : Set Space) (lo hi : ℝ)
    (criterion : ℝ → Set Space → (ℝ → Set Space) → Prop) : Prop :=
    ∃ u : 0 ≤ P.A+10*N, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ᶠ L : ℝ in atTop, Q < L ∧
    ∃ C E₀ B₀ Z F : ℝ, 0 ≤ E₀ ∧ 0 ≤ B₀ ∧ 0 ≤ Z ∧ 0 ≤ F ∧
    ∀ S ≥ L, ∀ hS : Rel.Collision.A+7000 ≤ S, ∀ᶠ Λ : ℝ in atTop,
      d.Observations x y ε P P₀ R N Q L (Sensors.radial _ u S hS) α B lo hi C Λ E₀ B₀ Z F
        (fun p => criterion Λ p.E p.U)

variable {d x y ε P P₀ R N Q}
    {B : Set Space} {lo hi : ℝ} {criterion : ℝ → Set Space → (ℝ → Set Space) → Prop}

theorem Trials.reference (h : Trials d x y ε P P₀ R N Q B lo hi criterion) :
    Reference d x y ε P P₀ R N Q := by
  obtain ⟨_,u⟩ := h
  obtain ⟨L,ql,C,_,_,_,_,_,_,_,_,k⟩ := (u (fun _ => 0) (fun _ => le_rfl)).exists
  refine ⟨L,ql,?_⟩
  filter_upwards [k _ (le_max_left L (Rel.Collision.A+7000)) (le_max_right _ _)] with Λ w
  exact ⟨_,C,w.2.2.2.1⟩

/-- The comparison requires no new hypothesis on the operating construction.
The area constant is chosen before the six Coulomb rates. -/
theorem operating (h : d.Operating x y ε criterion) :
  ∃ B, Regular B ∧ closure B ⊆ core d.v.R d.v.z ∧ ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧
  ∃ (P : Parameters) (P₀ R N Q : ℝ), Column.Shared x y P.A P₀ ∧
    P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧ 0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
    Trials d x y ε P P₀ R N Q B lo hi criterion ∧
    ∃ K, 0 ≤ K ∧ ∀ᶠ Λ : ℝ in atTop, AreaBound d x y ε P P₀ R N Q K Λ := by
  obtain ⟨A,b,i,l,k,p,m,P,D,R,N,Q,shared,hc,hq,pa,pd,pr,pn,dq,u⟩ := h
  have j : Trials d x y ε P D R N Q A l k criterion := u
  exact ⟨A,b,i,l,k,p,m,P,D,R,N,Q,shared,hc,hq,pa,pd,pr,pn,dq,j,
    area d x y ε P D R N Q j.reference (by positivity)⟩

end CollarEnergy
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
