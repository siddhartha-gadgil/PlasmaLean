/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronRadial

/-! # An antipodal release factor at half the full flight time -/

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

namespace Ballistic
open Pulse.Sample MaxwellGroup
variable {φ : Point → ℝ} {t T K : ℝ} {Z V : ℝ → RelJump.Square}

namespace Passage
variable {A : Set Space} {q : Space → ℝ} {R : Cloud}

open Charged
variable {r : Physical d L hi α K} {D : ℝ} {U : Set Space}

theorem one_passes (d₀ : 0 ≤ D) (a : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D)
    (u : s < t-3.227*D) {z : Point} (i : z.1 ∈ A)
    (h : Kernel.kineticTest Collision.N z.2 ∈ Ioo (11489:ℝ) 16290) :
    passed A true t s z ∨ passed A true t s (turn reverse z) := by
  by_cases l : (shift (t-s) z).1 ∈ A
  · refine Or.inr ⟨i,fun j => ?_⟩
    have v := a _ l _ j
    change dist (z.1 + (t-s) • speed z.2)
      (z.1 + (t-s) • speed (reverse z.2)) ≤ D at v
    have p : 0 < t-s := by linarith
    rw [reverse_speed,dist_add_left,smul_neg,dist_eq_norm,sub_neg_eq_add,← two_smul ℝ,
      norm_smul,norm_smul,Real.norm_of_nonneg p.le,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      at v
    linarith only [u,v,mul_lt_mul_of_pos_left (speed_window h).1 p]
  exact Or.inl ⟨i,l⟩

def reflect (R : Cloud) : Cloud := Lp.compMeasurePreserving (turn reverse) (turn_mp reverse) R

theorem reflect_ae (R : Cloud) :
    ∀ᵐ z, reflect R z = R (turn reverse z) := Lp.coeFn_compMeasurePreserving R (turn_mp reverse)

theorem reflect_inner (y : Isotropic d L hi Y) (g : RadialHistory b Y V)
    (p : s ∈ Ioo (0:ℝ) 10) (R : Cloud) :
    ⟪reflect R,neutron (V s)⟫ = ⟪R,neutron (V s)⟫ := by
  let f := fun z => neutron (V s) z * R z
  have h := integral_map (turn_mp reverse).measurable.aemeasurable (f:=f) (by
    rw [(turn_mp reverse).map_eq]
    exact ((Lp.memLp (neutron (V s))).integrable_mul (Lp.memLp R)).aestronglyMeasurable)
  rw [(turn_mp reverse).map_eq] at h
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial]
  refine Eq.trans ?_ h.symm
  apply integral_congr_ae
  filter_upwards [turn_source y g reverse p,reflect_ae R] with z u v
  unfold f
  rw [u,v]

theorem reflect_gap (a : MeasurableSet A) (e : ⇑R =ᵐ[volume] screen A q)
    (j : ∀ p, q (reverse p) = q p) (t s : ℝ) :
    ‖reflect (gate a R true t s) - gate a R true t s‖ ≤ ‖R‖ := by
  apply Lp.norm_le_norm_of_ae_le
  have h := gate_ae a e true t s
  filter_upwards [Lp.coeFn_sub (reflect (gate a R true t s)) (gate a R true t s),
    reflect_ae (gate a R true t s),(turn_mp reverse).quasiMeasurePreserving.ae h,h,e]
    with z o v l u f
  rw [o,Pi.sub_apply,v,l,u,f]
  change ‖(if _ then q (reverse z.2) else 0) - _‖ ≤ _
  rw [j]
  by_cases b : z.1 ∈ A
  · rw [screen,ite_eq_left b]
    split <;> split <;> simp
  simp [passed,screen,turn,b]

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
