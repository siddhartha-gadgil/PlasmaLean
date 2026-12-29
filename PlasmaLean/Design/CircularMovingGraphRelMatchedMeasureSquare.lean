/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureGeometry

/-! # A uniform initial L² discrepancy bound for translated kinetic launches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
namespace Resolved
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}

/-- A compact six-species momentum set covering the sharp and resolved
spectra for all space points and device lengths. -/
def window (x : Zone v.a c 1) (R : ℝ) : Set PhasePoint :=
  (univ ×ˢ closedBall (0:Space) R) ∪ tsupport (distribution x 1)

theorem window_compact (x : Zone v.a c 1) (R : ℝ) : IsCompact (window x R) :=
  (isCompact_univ.prod (isCompact_closedBall _ _)).union (dist_compact x 1)

theorem Profile.window (a : Profile J x e w Λ Rₘ C K D S)
    {j : PhasePoint} (m : j ∉ Resolved.window x Rₘ) (z : Space) (θ : ℝ) :
    launch x e (J.state w Λ S) (z,j) = 0 ∧ distribution x θ j = 0 := by
  constructor
  · exact Classical.byContradiction fun h =>
      m (Or.inl ⟨mem_univ _,mem_closedBall_zero_iff.mpr (a.data.support _ h).2⟩)
  have f : distribution x 1 j = 0 := Classical.byContradiction fun h =>
    m (Or.inr (subset_tsupport _ h))
  simp only [distribution,one_mul] at f
  rw [distribution,f,mul_zero]

def cost (x : Zone v.a c 1) (R r : ℝ) : ℝ :=
  volume.real (ball (0:Space) r) * Flight.Species.μ.real (window x R)

theorem cost_nonneg (x : Zone v.a c 1) (R r : ℝ) : 0 ≤ cost x R r :=
  mul_nonneg measureReal_nonneg measureReal_nonneg

theorem Profile.square (a : Profile J x e w Λ Rₘ C K D S) (pr : 0 ≤ r)
    {θ B : ℝ} (e₀ : value Y 0 = distribution x θ)
    (h : ∀ t ∈ ball (b+z) r, ∀ y,
      |launch x e (J.state w Λ S) (t,y) - distribution x θ y| ≤ B) :
    phaseDistance b z r a.data.total Y 0 ≤ cost x Rₘ r * B^2 := by
  let A := ball (b+z) r ×ˢ Resolved.window x Rₘ
  have m : MeasurableSet A := measurableSet_ball.prod (window_compact x Rₘ).measurableSet
  have u : ν A ≠ ⊤ := by
    unfold A
    rw [Flight.Species.ν,Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_ball_lt_top.ne (window_compact x Rₘ).measure_lt_top.ne
  have eq : cost x Rₘ r = ν.real A := by
    rw [cost,show ν.real A = volume.real (ball (b+z) r) * Flight.Species.μ.real (Resolved.window x Rₘ)
      from measureReal_prod_prod _ _,Measure.addHaar_real_ball _ _ pr,
      Measure.addHaar_real_ball _ _ pr]
  rw [phaseDistance_eq,e₀,eq,← smul_eq_mul,← setIntegral_const,
    ← integral_indicator m,← integral_indicator (measurableSet_ball.prod MeasurableSet.univ)]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => indicator_nonneg
    (fun _ _ => sq_nonneg _) t) (integrable_indicator_iff m |>.mpr (integrableOn_const u)) ?_
  filter_upwards [a.data.law] with t ht
  by_cases q : t.1 ∈ ball (b+z) r
  · rw [indicator_of_mem (show t ∈ ball (b+z) r ×ˢ univ from ⟨q,mem_univ _⟩),ht]
    by_cases j : t.2 ∈ Resolved.window x Rₘ
    · rw [indicator_of_mem (show t ∈ A from ⟨q,j⟩)]
      exact pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact h _ q _) _
    obtain ⟨g,k⟩ := a.window j t.1 θ
    rw [indicator_of_notMem (show t ∉ A from fun d => j d.2)]
    change ‖launch _ _ _ (t.1,t.2) - _‖^2 ≤ _
    simp [g,k]
  rw [indicator_of_notMem (show t ∉ ball (b+z) r ×ˢ univ from fun d => q d.1),
    indicator_of_notMem (show t ∉ A from fun d => q d.1)]

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
