/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltForcing

/-! # The speed expansion and its mixed jets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

/-- Recurrence for the coefficients in the speed expansion. The implicit
time derivative of the preceding row comes from the radial streaming
factor `1-v*z`, including its sign. -/
structure Chain (y : ℕ → ℝ → ℝ → ℝ) : Prop where
  poly : ∀ n, Poly (y n)
  initial : ∀ n z, y n 0 z = z^n
  first : ∀ t z, dt (y 0) t z = meridian 0 (y 0 t) z
  next : ∀ n t z,
    dt (y (n+1)) t z = meridian 0 (y (n+1) t) z + z * dt (y n) t z

theorem exists_chain : ∃ y, Chain y := by
  let T := {f : ℝ → ℝ → ℝ // Poly f}
  obtain ⟨f,p,v,z⟩ := Poly.zero.start 0
  choose g h i q using fun (n : ℕ) (a : T) => a.property.t.timesZ.start (n+1)
  let y : ℕ → T := Nat.rec ⟨f,p⟩ (fun n a => ⟨g n a,h n a⟩)
  refine ⟨fun n => (y n).val,fun n => (y n).property,?_,?_,fun n => q n (y n)⟩
  · rintro (_ | n)
    · exact v
    · exact i n (y n)
  exact fun t u => (z t u).trans (add_zero _)

def jet (y : ℕ → ℝ → ℝ → ℝ) (j k n : ℕ) := dz^[k] (dt^[j] (y n))

variable {y : ℕ → ℝ → ℝ → ℝ}

theorem jet_space (y : ℕ → ℝ → ℝ → ℝ) (j k n : ℕ) :
    jet y j (k+1) n = dz (jet y j k n) := Function.iterate_succ_apply' ..

theorem Chain.regular (c : Chain y) (j k n : ℕ) : Poly (jet y j k n) := by
  induction k with
  | zero =>
    unfold jet
    rw [Function.iterate_zero_apply]
    induction j with
    | zero => exact c.poly _
    | succ j h => rw [Function.iterate_succ_apply']; exact h.t
  | succ k h => rw [jet_space]; exact h.z

theorem Chain.jet_time (c : Chain y) (j k n : ℕ) :
    jet y (j+1) k n = dt (jet y j k n) := by
  induction k with
  | zero => exact Function.iterate_succ_apply' ..
  | succ k h => rw [jet_space,jet_space,h,(c.regular j k n).commute]

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
