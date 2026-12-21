/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStressSheet
public import PlasmaLean.Design.CircularStressPeriod

/-! # Realizing a chosen pressure drop with zero poloidal circulation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Stress

open PhaseData

open scoped RealInnerProductSpace

def ZeroPeriod (K : Map3) (F : Space → Space) :=
  ∀ u : ℝ, (∫ s in (0:ℝ)..2*π, ⟪F (K (s,u)),fderiv ℝ K (s,u) (1,0)⟫) = 0

def Realized (P : Poly) (R z : ℝ → ℝ → ℝ) (L μ p q t x r : ℝ) :=
  ∃ tr : AnalyticTrace (torusMap R z) (target P ∘ torusMap R z) t x r,
    ∃ (δ : ℝ) (V : Space → Space), 0 < δ ∧ (∀ y, V (torusMap R z y) = tr.X y) ∧
    Sheet P R z V δ L μ p q ∧ ZeroPeriod (torusMap R z) (L • target P) ∧
    ZeroPeriod (torusMap R z) (L • V)

theorem realize {P : Poly} {R z : ℝ → ℝ → ℝ} {L μ p q ι t x r a b : ℝ}
    (hh : IsHarmonic P) (h : IrrationalTorus P R z ι)
    (c : ConfiningCore (L • target P) R z a b)
    (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (tr : CollarTrace (torusMap R z) (target P ∘ torusMap R z) t x r)
    (pm : 0 < μ) (scale : L^2*t = μ*(p-q)) : Realized P R z L μ p q t x r := by
  obtain ⟨A,δ,pd,V,vac,_,val,_⟩ := tr
  refine ⟨A,δ,V,pd,val,sheet_balance hh h c A pd vac val pm scale,seed_period h hh L,?_⟩
  intro u
  simp only [Pi.smul_apply,val]
  exact trace_period A ak L u

end Stress

end PlasmaLean.Circular.Construction.Flow
