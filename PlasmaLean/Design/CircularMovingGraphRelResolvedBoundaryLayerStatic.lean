/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSequence

/-! # Uniform bounds on the angular reference and its static drift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {D H : ℕ → Flight.Field} {I : Space → Space} {η : ℝ} {γ : ℕ → ℝ}
    {α : Fin 6 → ℝ} {ψ : Phase → ℝ}

variable {r : Preparation} {c e R C K : ℝ} {Ω : Set Space}
  {x : Zone r c 1} {W : Data} (l : SpatialLaunch x e R C K Ω W)
  (hp : ∀ i, 0 ≤ α i)
theorem zero_bound {v : ℝ} (p : 0 ≤ v) : Bound (0 : Phase → ℝ) v :=
  ⟨MemLp.zero,by simpa [size] using p⟩

theorem zero_profile : TestProfile (0 : Phase → ℝ) :=
  ⟨fun _ => contDiff_const,HasCompactSupport.zero⟩

theorem zero_drift (e : ℝ) (D H : Space → Space)
    (rate : Fin 6 → ℝ → ℝ) (g : ℝ) :
    jump rate g 0 - advect e D H 0 = 0 := by
  ext z
  rw [Pi.sub_apply,jump_zero _ _ (fun _ _ => rfl)]
  simp [advect,derivative,show slot 0 z.2.1 = (0 : Space × Space → ℝ) from rfl]

include l

theorem uniform_static (i : Continuous I) :
    ∃ K > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → ∀ t : ℝ, 0 < t →
      let X := angular x e W (fun i r => α i/r^3) t
      Bound (X - launch x e W) K ∧
      Bound (advect e 0 I X - advect e 0 I (launch x e W)) K := by
  obtain ⟨A,_,a⟩ := angular_cylinder l
  obtain ⟨B,b⟩ := (cylinder_compact A R).exists_bound_of_continuousOn
    (drift_continuous e continuous_zero i).continuousOn
  obtain ⟨g,m,j⟩ := derivative_majorant l
  have u := self_bound (envelope_memLp l 2)
  have y := self_bound (m.const_smul |B|)
  have v := self_bound (launch_test l).mem
  have w := self_bound ((launch_test l).advect_mem e continuous_zero i)
  refine ⟨1+(_+_)+(_+_),add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    zero_lt_one (add_nonneg u.nonneg v.nonneg)) (add_nonneg y.nonneg w.nonneg),?_⟩
  intro α p t ht X
  have k : TestProfile X := angular_test l p ht
  have o : Bound X (size (envelope x e W)) := by
    refine ⟨k.mem,ENNReal.toReal_mono u.mem.eLpNorm_lt_top.ne ?_⟩
    apply eLpNorm_mono k.mem.aestronglyMeasurable
    intro z
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (envelope_nonneg ..)]
    exact angular_bound (cubic_nonneg p) x e W ht.le z
  have s : Bound (advect e 0 I X) (size (|B| • g)) := by
    have h := k.advect_mem e continuous_zero i
    refine ⟨h,ENNReal.toReal_mono y.mem.eLpNorm_lt_top.ne ?_⟩
    apply eLpNorm_mono h.aestronglyMeasurable
    intro z
    by_cases d : z ∈ cylinder A R
    · rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs |B|,abs_abs,mul_comm]
      exact ((derivative X z).le_opNorm _).trans
        (mul_le_mul ((j α p t ht.le z).trans (Real.le_norm_self _))
          ((b _ d).trans (le_abs_self _)) (norm_nonneg _) (norm_nonneg _))
    rw [advect,show derivative X z = 0 from (a _ _ _ d).2]
    simp
    positivity
  exact ⟨(o.sub v).mono ((le_add_of_nonneg_left zero_le_one).trans
    (le_add_of_nonneg_right (add_nonneg y.nonneg w.nonneg))),
    (s.sub w).mono (le_add_of_nonneg_left (add_nonneg zero_le_one
      (add_nonneg u.nonneg v.nonneg)))⟩

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
