/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedUniform

/-! # Normalizing the three occupied species of the calibrated physical launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)

def normalize {μ : Measure Space} (F : Packet μ) {m w : ℝ} (p : 0 < m) (b : 0 ≤ w)
    (s : Spherical μ) (h : w * μ.real univ = 1) : Matched.Seed where
  mass := m
  mass_pos := p
  law := ENNReal.ofReal w • μ
  prob := by
    constructor
    rw [← ENNReal.toReal_eq_one_iff,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal b]
    exact h
  spherical := fun e => (s e).smul_measure _
  packet :=
    { f := fun u => w * F.f u
      c := continuous_const.mul F.c
      k := F.k.mul_left
      p := fun u => mul_nonneg b (F.p u)
      eval := by
        intro g mg
        simp_rw [mul_assoc]
        rw [integral_const_mul,F.eval _ mg,integral_smul_measure,ENNReal.toReal_ofReal b,smul_eq_mul] }

theorem initial_spherical :
    Spherical (initialLaw z 0) ∧ Spherical (initialLaw z 1) ∧ Spherical (initialLaw z 2) := by
  have h : (0:ℝ) ∈ Icc 0 10 := by norm_num
  obtain ⟨d,t⟩ := fuel_laws a.ht z.d h
  refine ⟨d.spherical,t.spherical,?_⟩
  change Spherical (z.electronFlow 0)
  rw [z.electronFlow_eq h]
  exact (z.profile_laws h).2.spherical

def calibrated : Mixture where
  D := normalize (packets z 0) (masses_pos 0) (by norm_num : (0:ℝ) ≤ 2)
    (initial_spherical z).1 (by rw [show (initialLaw z 0).real univ = 1/2 from
      congrFun (initial_counts z) 0]; norm_num)
  T := normalize (packets z 1) (masses_pos 1) (by norm_num : (0:ℝ) ≤ 2)
    (initial_spherical z).2.1 (by rw [show (initialLaw z 1).real univ = 1/2 from
      congrFun (initial_counts z) 1]; norm_num)
  E := normalize (packets z 2) (masses_pos 2) (by norm_num : (0:ℝ) ≤ 1)
    (initial_spherical z).2.2 (by rw [show (initialLaw z 2).real univ = 1 from
      congrFun (initial_counts z) 2]; norm_num)

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
