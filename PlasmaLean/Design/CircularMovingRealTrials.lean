/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingDataMass

/-! # Uniform derivative tests in real Fourier coordinates -/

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


variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]


open Frequency

theorem DerivativeBounds.of_real_fourier
    {A : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    {T : X →L[ℝ] Y} {P : ℕ → Submodule ℝ X}
    {s : ℕ} (hs : 2 ≤ s)
    (S : ℕ → Finset FaceMode) (sym : ∀ n k, k ∈ S n → -k ∈ S n)
    (build : ∀ n, (Frequency.TwoFaces (S n) → ℝ) →ₗ[ℝ] X)
    (coeff : ∀ n, X → Frequency.TwoFaces (S n) → ℝ)
    (mem : ∀ n z, build n z ∈ P n)
    (expansion : ∀ n x, x ∈ P n → build n (coeff n x) = x)
    (inverse : ∀ n z, coeff n (build n z) = z)
    (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (h k : X → Label)
    (repr : ∀ n z, h (build n z) = realPoly (S n) (onFace z false) ∧
      k (build n z) = realPoly (S n) (onFace z true))
    (shape : ∀ x, ShapeDerivative i o (h x) (k x))
    {l : ℝ} (pl : 0 < l)
    (form : ∀ x v, A x v = l * totalEnergy (shape x) (shape v))
    (sy : ∀ x v, A x v = A v x)
    {C a b c : ℝ} (pc : 0 ≤ C) (pa : 0 ≤ a) (pb : 0 ≤ b) (plow : 0 ≤ c)
    (decay : ∀ n i j, |trialMatrix A (build n) i j| *
      R (tag (S n) i) (tag (S n) j) ^ (s+4) ≤
      C * min (R (tag (S n) i) 0) (R (tag (S n) j) 0))
    (norm : ∀ n z, ‖build n z‖^2 ≤ a * ∑ j, (R (tag (S n) j) 0 ^ s * z j)^2)
    (reverse : ∀ n z, (∑ j, (R (tag (S n) j) 0 ^ s * z j)^2) ≤ b * ‖build n z‖^2)
    (lower : ∀ n z, (∑ j, (Frequency.weight s (tag (S n) j) * z j)^2) ≤ c * ‖T (build n z)‖^2)
    (load : ∀ y, ∃ (f : Bool → Label) (L : ℝ), 0 ≤ L ∧ (∀ b, Continuous (f b)) ∧
      (∀ x, B x y = CoilControl.SmoothBoundary.cell (fun q => h x q * f false q) +
        CoilControl.SmoothBoundary.cell (fun q => k x q * f true q)) ∧
      ∀ n, loadMass (S n) s (f false) + loadMass (S n) s (f true) ≤ L) :
    DerivativeBounds A B T P := by
  obtain ⟨M,pM,coer⟩ := real_coercivity i o oi oo axis ci co nest
  refine DerivativeBounds.of_fourier hs 8 (fun n => Frequency.TwoFaces (S n)) (fun n => tag (S n))
    (fun n => tag_mult _) (fun n => build n) coeff mem expansion inverse
    (fun n => trialMatrix A (build n)) (fun n _ _ => sy _ _) (fun n => trialMatrix_pair A (build n))
    pc pa pb plow decay norm reverse lower (g := M/l) (by positivity) ?_ ?_
  · intro n z
    rw [form,← mul_assoc,div_mul_cancel₀ _ pl.ne']
    exact coer (S n) (sym n) z _ _ (shape _) (repr n z).1 (repr n z).2
  · intro y
    obtain ⟨f,L,pL,cf,eval,bd⟩ := load y
    refine ⟨fun n => data (S n) f,(2*π)^4 * L,by positivity,?_,?_⟩
    · intro n z
      rw [eval,(repr n z).1,(repr n z).2]
      exact data_pair (sym n) f cf z
    · intro n
      rw [data_mass (sym n)]
      exact mul_le_mul_of_nonneg_left (bd n) (by positivity)

end Persist
end PlasmaLean.Circular.Construction.Flow
