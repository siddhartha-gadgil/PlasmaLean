/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRapid
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeLaws

/-! # Electric and magnetic control from the stopped Maxwell histories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

open MaxwellGroup
variable {L C Z A η : ℝ}

theorem fields {T : ℝ} {p : 0 ≤ T} {k : MaxwellGroup.Kernel}
    {u : History T} {D : Flight.Field}
    (z : ∀ t ∈ Icc 0 T, ∀ x, ‖(k.observe (extend p u t) x,D.val t x)‖ ≤ Z) :
    FieldsAt (Species.E k p u) (Species.B k p D u)
      ((‖Transport.electric‖+‖Transport.magnetic‖)*Z) T := by
  intro t ht
  have i (x : Space) :
      ‖(Species.E k p u).val t x‖ ≤ (‖Transport.electric‖+‖Transport.magnetic‖)*Z ∧
      ‖(Species.B k p D u).val t x‖ ≤ (‖Transport.electric‖+‖Transport.magnetic‖)*Z := by
    let U : Transport.Values := (k.observe (extend p u t) x,D.val t x)
    have l : ‖U‖ ≤ Z := z _ ht _
    have b := add_le_add (Transport.electric.le_opNorm U) (Transport.magnetic.le_opNorm U)
    rw [← add_mul] at b
    have a := b.trans (mul_le_mul_of_nonneg_left l (by positivity))
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans a,
      (le_add_of_nonneg_left (norm_nonneg _)).trans a⟩
  exact ⟨fun x => (i x).1,fun x => (i x).2⟩

open Pulse.Retarded Pulse.Retarded.Tail
variable {τ β T e w Λ Q N R P₀ C₀ : ℝ} {v : Device τ β}
    {pw : 0 < w} {pΛ : 0 < Λ} {P : Kernel.Local.Reaction.Parameters} {p : 0 ≤ T}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)} {k : MaxwellGroup.Kernel}
    {s : Rel.Transfer.Sensors} {f₀ : Total} {δ ε : ℝ}

theorem run_fields (r : Run v pw pΛ e T p P P₀ R N Q L s f₀ k h δ)
    (bd : LaunchCap.Bounds v.v v.H C₀) (unit : k.UnitAt ε)
    (t : r.time = T)
    (z : ∀ a ∈ Icc 0 r.time,
      Retarded.size k r.pos.le (prefixHistory r.le r.u) C₀ a ≤ Z) :
    FieldsAt (Species.E k p r.u) (Species.B k p r.D r.u)
      ((‖Transport.electric‖+‖Transport.magnetic‖)*Z) T ∧
      ∀ a ∈ Icc 0 T, Angular.Truncated L (r.f a) := by
  have m (a : ℝ) (ha : a ∈ Icc 0 T) : a ∈ Icc 0 r.time := t.symm ▸ ha
  refine ⟨fields ?_,fun a ha => r.support a (m a ha)⟩
  intro a ha x
  have k₀ := Pulse.Discrepancy.observe_pair k r.pos.le (prefixHistory r.le r.u)
    r.D r.pulse.evolution.field.real (bd.background unit r.background) a x
  have j := k₀.trans (z a (m a ha))
  have y : extend r.pos.le (prefixHistory r.le r.u) a = extend p r.u a := by
    change prefixHistory r.le r.u (projIcc 0 r.time r.pos.le a) = r.u (projIcc 0 T p a)
    rw [projIcc_of_mem r.pos.le (m a ha),projIcc_of_mem p ha]
    rfl
  rw [y] at j
  exact j

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
