/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularKick

/-! # Magnetic integration by parts on the whole momentum space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset.Velocity
open Flight.Species Kernel
variable {l : ℝ}

open Average InnerProductSpace
variable {q P Rₘ C : ℝ} {j : Space} {S : Space →ₗ[ℝ] Space}
  {a : Preparation} {c N : ℝ} {z : Zone a c N}
  {f : Flight.Species.Seed (charges q)}

open Angular RelBackground
variable {F : Flight.Species.Phase → ℝ} {G : Flight.Species.Momentum → Space}


theorem turned_slice (a : TestProfile F) (q : ℝ) (x B e : Space) (i : Fin 6) :
    (∫ p, turned F q x B e (i,p)) =
      -(∫ p, F (x,i,p) * fieldTest q (Fields.cross B e) i p) := by
  have h := ((zero_spin B).smooth_parts (spin B).continuous (probe_c (masses_pos i) e)
    (slice_cont a x i) (Or.inr (slice_compact a x i))).2.2
  simp_rw [turned_eq a q x B e i]
  rw [integral_const_mul,h,mul_neg,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  rw [spin_probe (masses_pos i),fieldTest,mul_left_comm]
  rfl

theorem mobility_cont (q : ℝ) (e : Space) : Continuous (mobility q e) :=
  ((continuous_of_discreteTopology : Continuous (charges q)).comp continuous_fst).mul
    (continuous_const.inner LaunchStress.velocity_continuous)

theorem kick_cont (q : ℝ) (B : Space) : Continuous (kick q B) :=
  ((continuous_of_discreteTopology : Continuous (charges q)).comp continuous_fst).smul
    ((spin B).continuous.comp LaunchStress.velocity_continuous)


theorem partial_integrable (a : TestProfile F) (x : Space)
    {Y : Flight.Species.Momentum → Space × Space} (c : Continuous Y) :
    Integrable (fun p => derivative F (x,p) (Y p)) Flight.Species.μ := by
  have g : Continuous (fun p => derivative F (x,p) (Y p)) :=
    (a.derivative_cont.comp (continuous_const.prodMk continuous_id)).clm_apply c
  apply g.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (a.derivative_compact.isCompact.image continuous_snd)
  intro p h
  have w : (x,p) ∉ tsupport (derivative F) := fun m => h ⟨_,m,rfl⟩
  simp [image_eq_zero_of_notMem_tsupport w]

theorem turned_int (a : TestProfile F) (q : ℝ) (x B e : Space) :
    Integrable (turned F q x B e) Flight.Species.μ := by
  have c := (mobility_cont q e).smul ((continuous_const (y:=(0:Space))).prodMk (kick_cont q B))
  refine (partial_integrable a x c).congr ?_
  filter_upwards with p
  change derivative F (x,p) (mobility q e p • ((0:Space),kick q B p)) = _
  rw [map_smul,smul_eq_mul,turned]

theorem turned_integral (a : TestProfile F) (q : ℝ) (x B e : Space)
    (w : (fun y => F (x,y)) = f.val) :
    (∫ p, turned F q x B e p ∂Flight.Species.μ) =
      -test f.val (fieldTest q (Fields.cross B e)) := by
  rw [test,integral_prod _ (turned_int a _ _ _ _),
    integral_prod _ (test_integrable f (fieldTest_cont _ _)),← integral_neg,← w]
  exact integral_congr_ae (Eventually.of_forall (turned_slice a q x B e))

end Resolved.Onset.Velocity

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
