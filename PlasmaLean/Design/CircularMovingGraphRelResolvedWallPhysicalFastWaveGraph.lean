/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveMoment

/-! # Maxwell generator bounds uniform over momentum weights -/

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

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Relaxation
namespace Moment
variable {X : Species.Phase → ℝ} {G : Species.Momentum → Space}

variable {D : Set Space} {U : MaxwellGroup.State} {Y₁ : Space → MaxwellGroup.Fiber}

theorem curl_bound {a : Space} (h : ‖fderiv ℝ Y₁ a‖ ≤ C) :
    ‖curlFull Y₁ a‖ ≤ 3*C := by
  have q (i : Fin 3) : ‖curlPart i Y₁ a‖ ≤ C := by
    have u : ‖coord i‖ = 1 := by simp [coord]
    apply (MaxwellGroup.block_bound (coord i) (fderiv ℝ Y₁ a (coord i))).trans
    rw [u,one_mul]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (by rw [u,mul_one];exact h)
  unfold curlFull
  rw [Pi.add_apply,Pi.add_apply]
  exact (norm_add_le ..).trans ((add_le_add
    ((norm_add_le ..).trans (add_le_add (q 0) (q 1))) (q 2)).trans_eq (by ring))

theorem curl_zero {a : Space} (h : a ∉ tsupport Y₁) :
    curlFull Y₁ a = 0 := by
  have w : fderiv ℝ Y₁ a = 0 :=
    image_eq_zero_of_notMem_tsupport (fun y => h (tsupport_fderiv_subset ℝ y))
  have z (i : Fin 3) : MaxwellGroup.block (coord i) 0 = 0 := by
    ext j
    fin_cases j <;> simp [MaxwellGroup.block]
  simp [curlFull,curlPart,w,z]

theorem norm_support (h : IsCompact D) (m : ∀ᵐ x, ‖U x‖ ≤ C)
    (z : ∀ᵐ x, x ∉ D → U x = 0) :
    ‖U‖ ≤ Real.sqrt (volume.real D * C^2) := by
  apply Real.le_sqrt_of_sq_le
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  have a : Integrable (D.indicator (fun _ => C^2)) :=
    (integrable_indicator_iff h.measurableSet).mpr (integrableOn_const h.measure_lt_top.ne)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) a ?_).trans_eq ?_
  · filter_upwards [z,m] with x j k
    by_cases i : x ∈ D
    · rw [indicator_of_mem i]
      exact pow_le_pow_left₀ (norm_nonneg _) k 2
    simp [indicator_of_notMem i,j i]
  rw [integral_indicator h.measurableSet,setIntegral_const,smul_eq_mul]

theorem graph_bound (c : ContDiff ℝ 1 Y₁) (k : IsCompact D) (i : tsupport Y₁ ⊆ D)
    (h : ∀ x, ‖fderiv ℝ Y₁ x‖ ≤ C) (e : ∀ᵐ x, U x = Y₁ x) :
    ∃ V : MaxwellGroup.State, Graph U V ∧ ‖V‖ ≤ Real.sqrt (volume.real D * (3*C)^2) := by
  have cp : HasCompactSupport Y₁ := k.of_isClosed_subset (isClosed_tsupport _) i
  have b := curl_reg c cp
  have w : MemLp (curlFull Y₁) 2 volume :=
    (((b 0).1.add (b 1).1).add (b 2).1).memLp_of_hasCompactSupport
      (((b 0).2.add (b 1).2).add (b 2).2)
  refine ⟨w.toLp _,classical_graph c cp e w.coeFn_toLp,norm_support k ?_ ?_⟩
  · filter_upwards [w.coeFn_toLp] with x j
    rw [j]
    exact curl_bound (h x)
  filter_upwards [w.coeFn_toLp] with x j n
  exact j.trans (curl_zero (mt (@i x) n))

theorem generators (a : TestProfile X) (p : 0 ≤ C) :
    ∃ B > (0:ℝ), ∀ G : Species.Momentum → Space, Continuous G → (∀ y, ‖G y‖ ≤ C) →
      ∀ U : MaxwellGroup.State, (∀ᵐ x, U x = injection (Velocity.moment X G x)) →
      ∃ V : MaxwellGroup.State, Graph U V ∧ ‖V‖ ≤ B := by
  obtain ⟨K,_,g⟩ := derivative_bound a p
  let D := Prod.fst '' tsupport X
  have k : IsCompact D := a.compact.isCompact.image continuous_fst
  refine ⟨1+Real.sqrt (volume.real D * (3*(‖injection‖*K))^2),by positivity,?_⟩
  intro G c b U y
  have m := moment_smooth a c
  have z : tsupport (injection ∘ Velocity.moment X G) ⊆ D := by
    refine Subset.trans (closure_mono ?_) (moment_support a G)
    intro x hx j
    exact hx (by simp [j])
  have q (x : Space) : ‖fderiv ℝ (injection ∘ Velocity.moment X G) x‖ ≤ ‖injection‖ * K := by
    rw [fderiv_comp x injection.differentiableAt (m.differentiable one_ne_zero x),
      injection.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul_of_nonneg_left (g G c b x) (norm_nonneg _))
  obtain ⟨V,h,n⟩ := graph_bound (injection.contDiff.comp m) k z q y
  exact ⟨V,h,n.trans (le_add_of_nonneg_left zero_le_one)⟩

end Moment

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
