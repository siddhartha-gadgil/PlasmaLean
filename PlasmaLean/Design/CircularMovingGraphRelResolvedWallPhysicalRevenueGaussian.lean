/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueDistance

/-! # One realization and Gaussian thermal tails on every resolved distance -/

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

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit

/-- Simultaneous pathwise measurements on a single family of four thermal laws.
The clearance is rδ and the exponent depends on the squared ratio r²/η². -/
def Gaussian (r : Physical d L hi α K) (δ l η : ℝ) :=
  ∃ Q : Fin 4 → Measure Book,
    (∀ i, ∃ B, WeakSDE (domain b.R Λ) r.system i (Q i) B) ∧
    ∀ z ∈ Icc η (1 : ℝ), ∀ U : Set Space,
    (∀ x ∈ U, ∀ y ∈ launchSet v w Λ, z * δ ≤ dist x y) →
      impact Q U (count x J ε w Λ S) ≤ 18 * Real.exp (-(l * (z / η) ^ 2) / 2) ∧
      (IsClosed U → WallArrival.specific Q U (count x J ε w Λ S) ≤
        Fusion.keV * L * (18 * Real.exp (-(l * (z / η) ^ 2) / 2)))

theorem Gaussian.contact {r : Physical d L hi α K} {δ l z : ℝ}
    (g : Gaussian r δ l η) (j : z ∈ Icc η 1) :
    Contact r (z * δ) (l * (z / η) ^ 2) := by
  obtain ⟨Q,s,p⟩ := g
  exact ⟨Q,s,p z j⟩

theorem steady_threshold {A H : ℝ} (a : 0 ≤ A) (j : A ≤ H) (q : η ∈ Ioc (0 : ℝ) 1) :
    A ≤ H / η ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos q.1)]
  exact (mul_le_of_le_one_right a (pow_le_one₀ q.1.le q.2)).trans j

/-- The field ceiling is independent of both the accuracy and the
observation distances. The rate threshold is explicit once the charged
continuation constant and the cap on the field are known. -/
theorem gaussian (g : Chamber d L hi) {δ l : ℝ} (p : 0 < δ) (a : 1 ≤ l)
    (m : 240 * WallBirth.bound b.P ≤ l) :
    ∃ K ≥ (0 : ℝ), ∃ H > (0 : ℝ), ∀ η ∈ Ioc (0 : ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η ^ 2 ≤ α i) →
      ∃ r : Physical d L hi α K, Gaussian r δ l η := by
  obtain ⟨H,h,K,k,o⟩ := g.laws
  let C := fun i : Fin 4 => WallDiffusion.expPrice i L δ (capForce ε K i) l
  refine ⟨K,k,max H (∑ i, |C i|),h.trans_le (le_max_left ..),?_⟩
  intro η e α n j
  obtain ⟨r,Q,i⟩ := o α n (fun i b => (steady_threshold h.le (le_max_left ..) e).trans
    (j i (by
      intro y
      subst i
      exact b rfl)))
  have q : ∀ j, Process (domain b.R Λ) r.system j (Q j) :=
    fun j => (i j).choose_spec.toProcess
  refine ⟨r,Q,i,?_⟩
  intro z b₀ U s
  have u := zero_le_one.trans a
  have f : Guard ε K L (z * δ) (l * (z / η) ^ 2) α := by
    intro y
    have v : C y ≤ ∑ i, |C i| := (le_abs_self _).trans
      (Finset.single_le_sum (f:=fun i => |C i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ y))
    exact (price_gaussian y (Physical.positive_cap b g.room.le) p (capForce_nonneg ε k y)
      u e.1 b₀).trans ((div_le_div_of_nonneg_right (v.trans (le_max_right ..))
        (sq_nonneg η)).trans (j y.castSucc.castSucc (by fin_cases y <;> norm_num)))
  have l₀ : l ≤ l * (z / η) ^ 2 := le_mul_of_one_le_right u
    (one_le_pow₀ ((one_le_div e.1).mpr b₀.1))
  have h₀ := mul_pos (e.1.trans_le b₀.1) p
  exact ⟨r.exp_visits g.room.le (regular ..) q k (a.trans l₀) (m.trans l₀) f h₀ s,
    fun c => r.exp_joules g.room.le (regular ..) q k (a.trans l₀) (m.trans l₀) f h₀ c s⟩

end Fast.Charged

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
