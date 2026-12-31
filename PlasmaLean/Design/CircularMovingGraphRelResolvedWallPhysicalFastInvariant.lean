/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastUncut
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastLocalize

/-! # Independence of the aperture and of external initial data -/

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
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

variable {L' F' : ℝ} {hi' : Rel.Collision.A+7000 ≤ F'}

/-- The reference observation cap can be increased, even after taking
the limit and selecting a solution. -/
theorem Chamber.refit (h : Chamber d L hi) (f : L ≤ F)
    (y : Isotropic d L hi Y) (l : L ≤ L') (g : L' ≤ F') (a : TrialSource b hi') :
    ∃ V : ℝ → RelJump.Square, ∀ t ∈ Ioo (0:ℝ) 10,
      HasDerivAt Y (V t) t ∧ LocalRHS a L' t (Y t) (V t) := by
  obtain ⟨V,_,j⟩ := h.uncut f y
  refine ⟨V,fun t p => ?_⟩
  obtain ⟨d,X,e,u,o⟩ := j t p
  refine ⟨d,X,e,?_,?_⟩
  · filter_upwards [u] with z k i
    exact k (fun r => i (closedBall_subset_closedBall l r))
  let m := Sensors.radial _ b.box F' hi'
  have c : ∀ᵐ z : Space, Box m.v.M (atPoint X z) ∧ Ceiling fuels b.P.A (atPoint X z) :=
    o.mono fun _ k => ⟨k.1.mono
      (add_le_add_right (mul_le_mul_of_nonneg_right p.2.le a.safe.growth) _),k.2.1⟩
  have n : Measurable (collision a t X) := (Lp.stronglyMeasurable _).measurable
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable n)).mpr
  filter_upwards [c,o,Angular.collision_law (s:=m) (b:=v.a.p) a c t] with z q l₀ r
  have i : ∀ᵐ w ∂Species.μ, m.v.χ w.2 * atPoint X z w = atPoint X z w := by
    filter_upwards [l₀.2.2.1] with w k
    by_cases s : w.2 ∈ closedBall (0:Space) L
    · have i : m.v.χ w.2 = 1 :=
        Transfer.Window.outer_plateau _ b.box F' w.2
          ((mem_closedBall_zero_iff.mp s).trans (l.trans g))
      rw [i,one_mul]
    rw [k s,mul_zero]
  filter_upwards [r,l₀.2.2.2,m.raw_eq v.a.p b.P q.1 q.2 rfl i] with p j k t
  exact k.trans (j.trans t).symm

/-- Any two admissible preparations with the same reaction parameters
and the same radial seed on a region have identical limiting densities
there for the full observation period. Both the size of the apparatus
and the two numerical apertures may differ. -/
theorem Chamber.invariant
    {w' Λ' : ℝ} {S' : ℝ → Ray.MatrixField} {W' : Set Space}
    {d' : Loaded b W' S' w' Λ'} {Y' : ℝ → RelJump.Square}
    (h : Chamber d L hi) (f : L ≤ F) (y : Isotropic d L hi Y)
    (h' : Chamber d' L' hi') (f' : L' ≤ F') (y' : Isotropic d' L' hi' Y')
    {A : Set Space} (m : MeasurableSet A)
    (seed : ∀ᵐ z ∂Species.ν, z.1 ∈ A →
      radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) z =
      radialSeed x (Spatial.chargeUnit ε) (J.state w' Λ' (S' (w'/Λ'))) z)
    (t : ℝ) (p : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ z ∂Species.ν, z.1 ∈ A → Y t z = Y' t z := by
  obtain ⟨a⟩ := b.source (max F F') (hi.trans (le_max_left _ _))
  have e := max_le_max f f'
  obtain ⟨D,u⟩ := h.refit f y (le_max_left L L') e a
  obtain ⟨D',u'⟩ := h'.refit f' y' (le_max_right L L') e a
  let B := regionalMask m
  have i : B (Y 0) = B (Y' 0) := by
    apply Lp.ext
    filter_upwards [regionalMask_ae m y.initial,regionalMask_ae m y'.initial,seed]
      with z l c a
    rw [l,c]
    by_cases q : z ∈ onException A
    · rw [indicator_of_mem q,indicator_of_mem q,a q]
    rw [indicator_of_notMem q,indicator_of_notMem q]
  have b₁ : ContinuousOn (B ∘ Y) (Icc (0:ℝ) 10) := B.continuous.comp_continuousOn y.continuous
  have b₂ : ContinuousOn (B ∘ Y') (Icc (0:ℝ) 10) := B.continuous.comp_continuousOn y'.continuous
  have q := unique_path (U:=B ∘ D) (V:=B ∘ D') (a:=a) (L:=max L L') b₁ b₂ i
    (fun s e => ⟨B.hasFDerivAt.comp_hasDerivAt s (u s e).1,LocalRHS.restrict m (u s e).2⟩)
    (fun s e => ⟨B.hasFDerivAt.comp_hasDerivAt s (u' s e).1,LocalRHS.restrict m (u' s e).2⟩)
    t p
  change B (Y t) = B (Y' t) at q
  filter_upwards [regionalMask_ae m (X:=Y t) EventuallyEq.rfl,
    regionalMask_ae m (X:=Y' t) EventuallyEq.rfl] with z l r u
  have z' : z ∈ onException A := u
  rw [indicator_of_mem z'] at l r
  rw [← l,q,r]

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
