/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceMean
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassAllOne

/-! # Positive one-way flux of each thermal label, including helium -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Clock Gross.Cone
variable {D : Set Space}

namespace Orbit.Magnetic.Passage.Rice
open Gross.Tree Gross.Tree.Kinetic

variable {i : Fin 4} {P : Measure Book} {r : Measurement d}

open Gross Real

variable {a : Rel.Kernel.Preparation}

theorem normal_one (x : Zone a c 1) (i : Fin 4) {N : Space} (hn : N ≠ 0) :
    ∃ p : Space, 0 < Gross.density x i (1,p) ∧
      ⟪SI.speed i p,N⟫ ≠ 0 := by
  obtain ⟨p,hp⟩ := occupied_momentum x i
  suffices ∃ u : Space, 0 < Gross.density x i (1,u) ∧ ⟪u,N⟫ ≠ 0 by
    obtain ⟨u,hu,h⟩ := this
    refine ⟨u,hu,?_⟩
    rw [SI.speed,Capped.speedField,real_inner_smul_left,real_inner_smul_left]
    exact mul_ne_zero light_pos.ne' (mul_ne_zero (inv_ne_zero
      (Capped.shell_pos (SI.rest_pos _) _).ne') h)
  by_cases e : ⟪p,N⟫ = 0
  · have c : Continuous (fun t : ℝ => Gross.density x i (1,p + t • N)) :=
      (density_cont x _).comp (by fun_prop)
    have u := c.continuousWithinAt (x:=0) (s:=Ioi 0)
    have q : 0 < Gross.density x i (1,p+(0:ℝ) • N) := by simpa using hp
    have a : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht,m⟩ := (a.and (u.eventually (lt_mem_nhds q))).exists
    refine ⟨_,m,?_⟩
    rw [inner_add_left,e,zero_add,real_inner_smul_left]
    exact mul_ne_zero (ne_of_gt ht) (real_inner_self_pos.mpr hn).ne'
  exact ⟨p,hp,e⟩


theorem flux_positive (x : Zone a c 1) {R z : ℝ → ℝ → ℝ} (e : EmbeddedTorus R z) (i : Fin 4) :
    0 < amount x (torusMap R z) i (fun _ => 1) I := by
  let X := torusMap R z
  let q : Gross.Angle := (π,π)
  let f := integrand x X i (fun _ => 1)
  have cx : ContDiff ℝ 2 X := e.toPeriodicC2Torus.contDiff_torusMap
  have c : Continuous f := continuous _ _ _ _ cx continuous_const
  obtain ⟨p,hp,v⟩ := normal_one x i (normal_ne e q)
  have pos : 0 < f (q,1,p) := by
    change 0 < |Gross.density x i (1,p)| * (|(1:ℝ)| * |⟪_,_⟫|)
    rw [abs_one,one_mul]
    exact mul_pos (abs_pos.mpr hp.ne') (abs_pos.mpr v)
  let L := Ioo (0:ℝ) (2*π)
  let U := (L ×ˢ L) ×ˢ (Ioo (0:ℝ) 10 ×ˢ (univ : Set Space))
  have n : q ∈ L ×ˢ L := by
    have m : π ∈ L := ⟨pi_pos,by linarith [pi_pos]⟩
    exact ⟨m,m⟩
  have o : IsOpen U := (isOpen_Ioo.prod isOpen_Ioo).prod (isOpen_Ioo.prod isOpen_univ)
  have m : (Function.support f ∩ U).Nonempty :=
    ⟨(q,1,p),ne_of_gt pos,n,by norm_num,mem_univ p⟩
  have j : U ⊆ Gross.window I := Set.prod_mono
    (Set.prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self)
    (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
  apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (nonneg _ _ _ _))
    (integrable _ _ _ _ cx continuous_const measurableSet_Icc)).mpr
  exact ((c.isOpen_support.inter o).measure_pos volume m).trans_le
    (measure_mono (inter_subset_inter_right _ j))

end Orbit.Magnetic.Passage.Rice
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
