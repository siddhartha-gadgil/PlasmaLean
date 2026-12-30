/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceAxis

/-! # A common quadratic floor for separated polarizations -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Sensor

theorem pair_zero_perpendicular {e : Space} (j : pair d D e = 0) :
    Perpendicular d D e := by
  apply mixed_kernel d D e (σ:=0) ⟨le_rfl,zero_le_one⟩
  simp [Onset.Skew.blend,j]

theorem pair_nonzero (a : 0 < δ) {e f : Space} (p : ‖e‖ = 1) (q : ‖f‖ = 1)
    (i : |⟪e,f⟫| < 1) :
    0 < max ‖pair d (rim v w Λ δ) e‖ ‖pair d (rim v w Λ δ) f‖ := by
  by_contra! h
  have u := norm_le_zero_iff.mp ((max_le_iff.mp h).1)
  have w := norm_le_zero_iff.mp ((max_le_iff.mp h).2)
  rcases at_most_one_axis p q a a (pair_zero_perpendicular u)
    (pair_zero_perpendicular w) with l|l
  · rw [l,real_inner_self_eq_norm_sq,q,one_pow,abs_one] at i
    exact lt_irrefl _ i
  rw [l,inner_neg_left,real_inner_self_eq_norm_sq,q,one_pow,abs_neg,abs_one] at i
  exact lt_irrefl _ i

theorem pair_margin (d : BalancedPulse b W S w Λ L F hi rate)
    (a : 0 < δ) {ρ : ℝ} (r : ρ < 1) :
    let D := rim v w Λ δ
    ∃ μ > (0:ℝ), ∀ e f : Space, ‖e‖ = 1 → ‖f‖ = 1 → |⟪e,f⟫| ≤ ρ →
      μ ≤ ‖pair d D e‖ ∨ μ ≤ ‖pair d D f‖ := by
  intro D
  let T := (sphere (0:Space) 1 ×ˢ sphere (0:Space) 1) ∩ {p | |⟪p.1,p.2⟫| ≤ ρ}
  let g (p : Space × Space) := max ‖pair d D p.1‖ ‖pair d D p.2‖
  have k : IsCompact T := ((isCompact_sphere _ _).prod (isCompact_sphere _ _)).inter_right
    (isClosed_le (continuous_fst.inner continuous_snd).abs continuous_const)
  have h : Continuous g := ((pair d D).continuous.comp continuous_fst).norm.max
    ((pair d D).continuous.comp continuous_snd).norm
  have u (e f : Space) (p : ‖e‖ = 1) (q : ‖f‖ = 1) (l : |⟪e,f⟫| ≤ ρ) :
      (e,f) ∈ T := ⟨⟨mem_sphere_zero_iff_norm.mpr p,mem_sphere_zero_iff_norm.mpr q⟩,l⟩
  by_cases i : T.Nonempty
  · obtain ⟨z,⟨⟨j,k⟩,v⟩,m⟩ := k.exists_isMinOn i h.continuousOn
    have l : |⟪z.1,z.2⟫| ≤ ρ := v
    refine ⟨g z,pair_nonzero (e:=z.1) (f:=z.2) (d:=d) a (mem_sphere_zero_iff_norm.mp j)
      (mem_sphere_zero_iff_norm.mp k) (l.trans_lt r),?_⟩
    intro e f p q l
    have r : g z ≤ g (e,f) := m (u e f p q l)
    change g z ≤ max ‖pair d D e‖ ‖pair d D f‖ at r
    exact le_max_iff.mp r
  exact ⟨1,zero_lt_one,fun e f p q l => (i ⟨_,u e f p q l⟩).elim⟩

/-- In any separated pair of unit directions, a member can be selected
before the rates with a lower bound independent of the pair. -/
theorem pair_floor (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (a : 0 < δ) {ρ : ℝ} (l : ρ < 1) :
    let D := rim v w Λ δ
    ∃ c > (0:ℝ), ∀ e f : Space, ‖e‖ = 1 → ‖f‖ = 1 → |⟪e,f⟫| ≤ ρ →
      ∃ g, (g = e ∨ g = f) ∧ ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
        c*(1+s+t)^2 ≤ price D g (affine dc s t) := by
  intro D
  obtain ⟨μ,q,k⟩ := pair_margin dc a l
  obtain ⟨m,u,b⟩ := weighted_floor r p a
  let η := min 1 μ
  have j : 0 < η := lt_min zero_lt_one q
  refine ⟨m*η^2,by positivity,?_⟩
  intro e f h i z
  obtain ⟨g,v,n,s⟩ : ∃ g, (g = e ∨ g = f) ∧ ‖g‖ = 1 ∧ μ ≤ ‖pair dc D g‖ := by
    rcases k e f h i z with t|t
    · exact ⟨e,Or.inl rfl,h,t⟩
    exact ⟨f,Or.inr rfl,i,t⟩
  refine ⟨g,v,?_⟩
  intro x hx y hy
  have c : η*(1+x+y) ≤ 1+(x+y)*‖pair dc D g‖ := by
    rw [show η*(1+x+y) = η+(x+y)*η by ring]
    exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans s) (add_nonneg hx hy))
  rw [mul_assoc,← mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) c 2) u.le).trans
    (b g n x hx y hy)

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
