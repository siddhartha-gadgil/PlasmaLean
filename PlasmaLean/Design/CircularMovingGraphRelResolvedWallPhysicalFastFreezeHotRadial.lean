/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeHotLaunch

/-! # Kinetic ceiling along the entire radial fuel path -/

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



theorem shell_invariant (m : ℝ) : Angular.Invariant (shellK m) := by
  intro p q e
  rw [shellK,shellK,e]

theorem radial_moment {X : Total} (y : Isotropic d L hi Y)
    (e : ⇑X =ᵐ[Species.ν] ⇑(Y 0)) {g : Space → ℝ}
    (c : Continuous g) (r : Angular.Invariant g) :
    ∀ᵐ z, ∀ i : Fin 6, Inventory.read i g (atPoint X z) =
      Inventory.read i g (atPoint d.profile.data.total z) := by
  filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top X,
    Measure.ae_ae_of_ae_prod (e.trans y.initial),
    RelFiber.curry_ae ENNReal.one_ne_top d.profile.data.total,
    Measure.ae_ae_of_ae_prod d.profile.data.law] with z a h j k i
  let f := fun p : Space => launch x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) (z,i,p)
  let U := atPoint d.profile.data.total z
  have n : (fun p : Space => U (i,p)) =ᵐ[volume] f := species_ae (j.trans k) i
  have s : Exterior.confined b.Rₘ U := by
    filter_upwards [j.trans k] with p u m
    rw [show U p = _ from u]
    exact of_not_not fun q => m (mem_closedBall_zero_iff.mpr (d.initial.support _ q).2)
  have m : Integrable (g * f) volume := (read_integrable i c s).congr
    (n.mono fun p q => by rw [Pi.mul_apply,← q,mul_comm])
  have w := scalar_integral m
  rw [part_mul r] at w
  refine Eq.trans ?_ (w.trans ?_)
  · apply integral_congr_ae
    filter_upwards [species_ae (a.trans h) i] with p l
    change atPoint X z (i,p) * g p = g p * Angular.part .scalar f p
    exact (congrArg (· * g p) l).trans (mul_comm _ _)
  · apply integral_congr_ae
    filter_upwards [n] with p l
    change g p * f p = U (i,p) * g p
    rw [l,mul_comm]

theorem moment_decrease (h : Chamber d L hi) (f : L ≤ F) (y : Isotropic d L hi Y)
    (p : t ∈ Icc (0:ℝ) 10) {X : Total} (q : ⇑X =ᵐ[Species.ν] ⇑(Y t))
    (s : Truncated L X) {g : Space → ℝ}
    (c : Continuous g) (r : Angular.Invariant g) (n : ∀ p, 0 ≤ g p) :
    ∀ᵐ z, ∀ i : Fin 6, i = 0 ∨ i = 1 →
      Inventory.read i g (atPoint X z) ≤ Inventory.read i g (atPoint d.profile.data.total z) := by
  have a : (0:ℝ) ∈ Icc 0 10 := by norm_num
  obtain ⟨Z,e,k⟩ := h.full y a
  filter_upwards [Measure.ae_ae_of_ae_prod (fuel_decrease h f y a p.1 p.2),
    Measure.ae_ae_of_ae_prod q,Measure.ae_ae_of_ae_prod e,h.eligible y p q s,h.eligible y a e k,
    RelFiber.curry_ae ENNReal.one_ne_top X,RelFiber.curry_ae ENNReal.one_ne_top Z,
    radial_moment y e c r] with z j k l u v x w a i m
  rw [← a i]
  refine integral_mono_ae (read_integrable i c u.2.2) (read_integrable i c v.2.2) ?_
  filter_upwards [species_ae j i,species_ae (x.trans k) i,species_ae (w.trans l) i]
    with p a b e
  exact mul_le_mul_of_nonneg_right (b.trans_le ((a m).trans_eq e.symm)) (n p)

theorem FuelLimit.heat {N : ℝ} (u : FuelLimit d N)
    (h : Chamber d L hi) (f : L ≤ F) (y : Isotropic d L hi Y)
    (p : t ∈ Icc (0:ℝ) 10) {X : Total} (q : ⇑X =ᵐ[Species.ν] ⇑(Y t))
    (s : Truncated L X) : ∀ᵐ z, fuelHeat (atPoint X z) ≤ 22.5 * N := by
  filter_upwards [u.kinetic,moment_decrease h f y p q s
    (shellK_smooth Collision.positive.1).continuous (shell_invariant _) (shellK_nonneg _),
    moment_decrease h f y p q s (shellK_smooth Collision.positive.2.1).continuous
      (shell_invariant _) (shellK_nonneg _)] with z a i j
  exact (add_le_add (i 0 (.inl rfl)) (j 1 (.inr rfl))).trans a

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
