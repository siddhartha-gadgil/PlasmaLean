/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewFinite
public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewVacuumMaps

/-! # Independence under an arbitrary common geometric lift -/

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

namespace Audit
open FiniteLift WallVacuum

namespace Custom

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {γ h L : ℝ}

variable {T S Φ : Space ≃ₜ Space}

/-- Direct recognition of a C² common lift. In particular its displacement
does not have to be small in any norm. -/
theorem geometric (h : RegularMove Ψ) {L : Set Space}
    (k : IsCompact L) (s : L ⊆ W) (e : EqOn T id Lᶜ)
    (c : ContDiff ℝ 2 T) (d : ∀ x, 0 < (fderiv ℝ T x).det)
    (a : ∀ z, T (movedPoint Ψ i z) = movedPoint Ψ i z + f z • movedNormal Ψ i z)
    (b : ∀ z, T (movedPoint Ψ o z) = movedPoint Ψ o z + g z • movedNormal Ψ o z) :
    Motion i o Ψ W f g (⇑T-id) T := by
  obtain ⟨t,supp⟩ := compact_chart k s e c d
  have x z : (⇑T-id : Space → Space) (movedPoint Ψ i z) = f z • movedNormal Ψ i z :=
    add_left_cancel ((t.chart _).symm.trans (a z))
  have y z : (⇑T-id : Space → Space) (movedPoint Ψ o z) = g z • movedNormal Ψ o z :=
    add_left_cancel ((t.chart _).symm.trans (b z))
  have w : ContDiff ℝ 2 (⇑T-id) := c.sub contDiff_id
  have l := w.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)
  refine ⟨w,⟨l,l,l,supp,?_,?_,?_,?_⟩,x,y,t⟩ <;> intro z <;>
    simp only [x,y,real_inner_smul_left,real_inner_self_eq_norm_sq,h.normal_unit,one_pow,mul_one]

/-- From another common lift to the fixed chart. The same physical fields,
densities, energy, thermal cost and density distance are realized. -/
theorem Comparison.transfer (a : Comparison v H μ p q i o Ψ W C f g V Φ)
    (u : WallData v H μ p q b i o U J D W Ψ C) (gH : GlobalMagnetic H) {L : Set Space}
    (k : IsCompact L) (s : L ⊆ W) (e : EqOn T id Lᶜ)
    (c : ContDiff ℝ 2 T) (d : ∀ x, 0 < (fderiv ℝ T x).det)
    (x : ∀ z, T (movedPoint Ψ i z) = movedPoint Ψ i z + f z • movedNormal Ψ i z)
    (y : ∀ z, T (movedPoint Ψ o z) = movedPoint Ψ o z + g z • movedNormal Ψ o z)
    (pg : 1 < γ) (r : Trial v W γ) :
    (∃ s : Trial v W γ, SameTrial H μ p q (⇑T-id) V T Φ r s) ∧
      0 ≤ r.changeEnergy H (⇑T-id) μ p q ∧
      (r.changeEnergy H (⇑T-id) μ p q = 0 → AtRest H r f g T) :=
  a.other (u.global_magnetic gH) _ T (geometric u.reg k s e c d x y) γ pg r

end Custom
end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
