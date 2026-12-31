/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronPairMean

/-! # A prefix estimate for half-diameter passage -/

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

variable {C : ℝ}

theorem pair_total (r : Physical d L hi α K)
    (src : ∀ s ∈ Icc (0:ℝ) 10, SourceAt v.a.p b.P (r.cells s) (Z s))
    (a : MeasurableSet A) (e : ⇑R =ᵐ[volume] screen A q)
    (j : ∀ p, q (reverse p) = q p) (q₀ : ∀ p, 0 ≤ q p)
    (d₀ : 0 ≤ D) (b₀ : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D)
    (y : Isotropic d L hi Y) (g : RadialHistory b Y V)
    (p : t ∈ Icc (0:ℝ) 10) (k : Tracking Z V C η) (c : 0 ≤ C)
    (f : η ∈ Ioc (0:ℝ) 1) :
    emitted r A q (max 0 (t-3.227*D)) ≤
      2*actual r A q true t + ‖R‖ * (10.5*C*η) := by
  let T := max 0 (t-3.227*D)
  have m : T ∈ Icc 0 t := ⟨le_max_left ..,max_le p.1 (sub_le_self _ (by positivity))⟩
  have u := Icc_subset_Icc_right p.2 m
  obtain ⟨i,l,z,_⟩ := k.prefix c f u
  have d : IntegrableOn (fun s => dist (Z s) (V s)) (Ioc 0 T) := by
    simp only [dist_eq_norm]; exact (i.sub l).norm
  have b := count_int (gate_cont a R true t) (gate_norm a e true t) (k.prefix c f p).1
  have h := count_int (gate_cont a R true t) (gate_norm a e true t) i
  have h₁ := count_int (G:=fun _ => R) continuous_const (fun _ => le_rfl) i
  have o : count (gate a R true t) Z T ≤ count (gate a R true t) Z t := by
    refine setIntegral_mono_set b ?_ (Eventually.of_forall (Ioc_subset_Ioc_right m.2))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s v
    exact (bounds r (src s ⟨v.1.le,v.2.trans p.2⟩) a e q₀ t).1
  rw [← count_emitted r a e u src,← count_actual r a e true p src]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left o (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left z (norm_nonneg R)))
  rw [count,count,← integral_const_mul,← integral_const_mul,
    ← integral_add (h.const_mul 2) (d.const_mul ‖R‖),
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  refine integral_mono_ae (h₁.mono_set Ioo_subset_Ioc_self)
    (IntegrableOn.mono_set ((h.const_mul 2).add (d.const_mul ‖R‖)) Ioo_subset_Ioc_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s w
  have v : s ∈ Ioo (0:ℝ) 10 := ⟨w.1,w.2.trans_le u.2⟩
  exact pair_error r (src s (Ioo_subset_Icc_self v)) a e j q₀ d₀ b₀
    ((lt_max_iff.mp w.2).resolve_left (not_lt.mpr w.1.le)) y g v

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
