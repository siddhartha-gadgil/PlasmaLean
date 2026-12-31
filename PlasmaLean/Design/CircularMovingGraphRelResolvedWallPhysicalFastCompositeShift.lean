/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFitted
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOpeningComposite
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedPrice

/-! # Initial variation and quantitative angular damping at positive delays -/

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

theorem Chamber.initial_price (h : Chamber d L hi) (y : Isotropic d L hi Y) :
    ∃ K > (0:ℝ), ∀ t ∈ Icc (0:ℝ) 10,
      Bound (⇑(Y t) - radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ)))) (t*K) := by
  obtain ⟨C,p,g⟩ := h.track y
  refine ⟨1+2*C,by linarith,?_⟩
  intro t ht
  rcases ht.1.eq_or_lt with q|q
  · subst t
    have v : Bound (0 : Species.Phase → ℝ) 0 := ⟨MemLp.zero ..,by simp [size]⟩
    rw [zero_mul]
    refine v.congr ?_
    filter_upwards [y.initial] with z e
    rw [Pi.zero_apply,Pi.sub_apply,e,sub_self]
  obtain ⟨χ,a,l⟩ := y.approximate t q
  have z := (l t ht).add (g q a t ht).2
  rw [sub_add_sub_cancel] at z
  exact z.mono (le_of_eq (by ring))

namespace Charged

theorem longer (x : Zone v.a c 1) (e : ℝ) (D : Data)
    (α : Fin 6 → ℝ) (t : ℝ) (p : 0 < s) (z : Species.Phase) (u : z.2.1 ≠ 5) :
    spin x e D (replace (fun i => α i * (t/s))) s z = spin x e D α t z := by
  unfold spin Angular.angular limitTrace Angular.evolve
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [replace]
  rw [ite_eq_right u]
  congr 2
  field_simp

theorem spin_damped (d : Loaded b W S w Λ) (p : 0 < s)
    (n : ∀ i, 0 ≤ α i) (a : ∀ i, i ≠ 5 → b.Rₘ^3/s^2 ≤ α i) {t : ℝ} (e : s ≤ t) :
    Bound ((Mild.marked slots).indicator
      (spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α t -
        radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ)))))
      (s * size (envelope x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))))) := by
  have k : 1 ≤ t/s := (one_le_div p).mpr e
  have l (i) (j : i ≠ 5) : (s^2)⁻¹ * b.Rₘ^3 ≤ α i * (t/s) :=
    (show (s^2)⁻¹ * b.Rₘ^3 = b.Rₘ^3/s^2 by ring).trans_le
      ((a i j).trans (le_mul_of_one_le_right (n i) k))
  have z (i) (_ : i ≠ 5) : 0 ≤ α i * (t/s) := mul_nonneg (n i) (zero_le_one.trans k)
  apply (bound (Diffusive.spin_rate d.profile.data (substituted z) p (substituted l))).congr
  filter_upwards with z
  by_cases v : z ∈ Mild.marked slots
  · rw [indicator_of_mem v,indicator_of_mem v,Pi.sub_apply,Pi.sub_apply,
      longer _ _ _ α t p z v]
  rw [indicator_of_notMem v,indicator_of_notMem v]

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
