/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGauss

/-! # A common reaction and control budget before fixing the layer width -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

variable {τ β c ε T M R P₀ K₀ w Λ N Q L F δ C₀ : ℝ}
    {v : Device τ β} {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {P : Parameters} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {e : ℝ} {k : MaxwellGroup.Kernel} {f₀ : Total} {u₀ : MaxwellGroup.State}

open Rel.Transfer.Sensors (growth reach)

/-- The phase and momentum bounds may be enlarged to cover both the
constant zones and every member of the prepared family. -/
theorem budgets (x : Zone v.a c 1) (e M Rₘ T : ℝ) (t : 0 ≤ T) :
    ∃ (P : Parameters) (P₀ N Q : ℝ), M ≤ P.A ∧ Rₘ ≤ P₀ ∧
    P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧ 0 < P₀ ∧ 0 ≤ N ∧ P₀ ≤ Q ∧ max 215000 reach ≤ Q ∧
    ∃ d : 0 ≤ P.A+T*N, ∀ F, ∀ g : Rel.Collision.A+7000 ≤ F,
    let s := Sensors.radial (P.A+T*N) d F g
    Nonempty (Mild.Source (charges e) T (P.loss+shift P) P.A N Q
      (combined P (s.theta v.a.p) (s.gain v.a.p P))) := by
  let P : Parameters := ⟨c,0.01,max 1 M,x.fit,by norm_num,le_trans zero_le_one (le_max_left _ _)⟩
  let P₀ := max 1 Rₘ
  have hp : 0 < P.A := lt_max_of_lt_left zero_lt_one
  obtain ⟨n,hn,bx⟩ := Rel.Kernel.Local.Reaction.shifted_box P
  let N := n + growth v.a.p P
  have nn : 0 ≤ N := add_nonneg hn (Sensors.growth_nonneg v.a.p P)
  have d : 0 ≤ P.A+T*N := add_nonneg hp.le (mul_nonneg t nn)
  refine ⟨P,P₀,N,max P₀ (max 215000 reach),le_max_right _ _,le_max_right _ _,
    rfl,rfl,hp,lt_max_of_lt_left zero_lt_one,nn,le_max_left _ _,le_max_right _ _,d,?_⟩
  intro F g
  let s := Sensors.radial (P.A+T*N) d F g
  obtain ⟨_,_,⟨i⟩⟩ := reaction_term P (s.theta v.a.p) e
  let i' : SourceTerm (charges e) P.loss n 215000 (reaction P (s.theta v.a.p)) := {
    i with
    growth := hn
    box := fun t _ _ hu => bx (Or.inl rfl) (s.theta v.a.p) le_rfl t hu
    reach := fun t r hr u hu => Rel.Kernel.Local.Reaction.shifted_radius P u
      (Or.inl rfl) (s.theta v.a.p) P.loss t r hr hu }
  exact ⟨(i'.add (s.term v.a.p P e)).source hp T (le_max_right P₀ _)⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
