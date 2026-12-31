/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeCount

/-! # The stationary masked reference solves the full local reaction law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open scoped Classical
open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}



variable {X : Total}

theorem launch_collision (h : Chamber d L hi) (f : L ≤ F) (y : Isotropic d L hi Y)
    (e : ⇑X =ᵐ[Species.ν] ⇑(Y 0)) (j : Truncated L X) (a : TrialSource b hi)
    (t : ℝ) : ∀ᵐ z, ∀ᵐ p ∂Species.μ,
      collision a t X (z,p) = rawLaw v.a.p b.P (atPoint X z) p := by
  let m := Sensors.radial _ b.box F hi
  have v₀ : (0:ℝ) ∈ Icc 0 10 := by norm_num
  have l := h.eligible y v₀ e j
  have c : ∀ᵐ z : Space, Box m.v.M (atPoint X z) ∧ Ceiling fuels b.P.A (atPoint X z) :=
    l.mono fun _ k => ⟨k.1.mono
      (add_le_add_right (mul_le_mul_of_nonneg_right v₀.2 a.safe.growth) _),k.2.1⟩
  filter_upwards [c,l,Angular.collision_law (s:=m) (b:=v.a.p) a c t] with z q l r
  have u : ∀ᵐ w ∂Species.μ, m.v.χ w.2 * atPoint X z w = atPoint X z w := by
    filter_upwards [l.2.2] with w k
    by_cases t : w.2 ∈ closedBall (0:Space) L
    · have i : m.v.χ w.2 = 1 :=
        Transfer.Window.outer_plateau _ b.box F w.2 ((mem_closedBall_zero_iff.mp t).trans f)
      rw [i,one_mul]
    rw [k t,mul_zero]
  exact EventuallyEq.trans r (m.raw_eq v.a.p b.P q.1 q.2 rfl u)

theorem Quiet.stationary (q : Quiet d A) (m : MeasurableSet (expand Λ A))
    (h : Chamber d L hi) (f : L ≤ F) (y : Isotropic d L hi Y)
    (a : TrialSource b hi) (p : t ∈ Icc (0:ℝ) 10) :
    LocalRHS a L t (regionalMask m (Y 0)) 0 := by
  obtain ⟨X,e,j⟩ := h.full y (show (0:ℝ) ∈ Icc 0 10 by norm_num)
  have b₀ : Box (b.P.A + 0*b.N) X := by
    filter_upwards [e,h.bounds y (show (0:ℝ) ∈ Icc 0 10 by norm_num)] with z k i
    rw [k]
    exact i.1
  have i := collision_mem a p
    (b₀.mono (add_le_add_right (mul_le_mul_of_nonneg_right p.1 a.safe.growth) _))
  let Z := i.toLp _
  have w : LocalRHS a L t (Y 0) Z := ⟨X,e,j,i.coeFn_toLp⟩
  have k : regionalMask m Z = 0 := by
    apply Lp.ext
    have r : Measurable (collision a t X) := (Lp.stronglyMeasurable _).measurable
    have v : MeasurableSet (onException (expand Λ A)) := measurable_fst m
    refine (regionalMask_ae m i.coeFn_toLp).trans (EventuallyEq.trans ?_
      (Lp.coeFn_zero ℝ 2 Species.ν).symm)
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (r.indicator v) measurable_const)).mpr
    filter_upwards [q.gate y e,launch_collision h f y e j a t] with z g k
    filter_upwards [k] with u l
    by_cases i : (z,u) ∈ onException (expand Λ A)
    · rw [indicator_of_mem i,l,rawLaw,g i,zero_mul]
      rfl
    exact indicator_of_notMem i _
  exact k ▸ w.restrict m

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
