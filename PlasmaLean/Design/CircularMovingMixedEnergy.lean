/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTotalCauchy
public import PlasmaLean.Design.CircularMovingAtom

/-! # Energy bounds for pairs of surface displacements -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open CurvedFace

open CoilControl.SmoothBoundary

open scoped ContDiff


open Frequency CoilControl PhaseData


namespace Frequency


/-- Off-diagonal bound at the natural energy scale. -/
theorem atom_mixed (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    {s : ℕ} (hs : 4 ≤ s)
    (shape : ∀ x : SurfacePair, ShapeDerivative i o (synthesis s x.1) (synthesis s x.2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b c : Bool) (k l : FaceMode),
      |totalEnergy (shape (atom s b k)) (shape (atom s c l))| ≤
        C * (Real.sqrt (R k 0) * Real.sqrt (R l 0)) := by
  obtain ⟨C,pC,bd⟩ := atom_upper i o oi oo axis ci co nest
  refine ⟨C,pC,?_⟩
  intro b c k l
  apply (totalEnergy_cauchy ci co _ _ (synthesis_continuous hs _) (synthesis_continuous hs _)
    (synthesis_continuous hs _) (synthesis_continuous hs _)).trans
  apply (mul_le_mul (Real.sqrt_le_sqrt (bd s b k (shape _)))
    (Real.sqrt_le_sqrt (bd s c l (shape _))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans
  rw [Real.sqrt_mul pC.le, Real.sqrt_mul pC.le,mul_mul_mul_comm,Real.mul_self_sqrt pC.le]

end Frequency
end Persist
end PlasmaLean.Circular.Construction.Flow
