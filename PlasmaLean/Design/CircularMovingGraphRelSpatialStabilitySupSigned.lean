/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupKinetic

/-! # Balances for signed phase deviations with transported derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Mild.Pulse Pulse.Retarded MaxwellGroup.Kirchhoff
open Average (V V_smooth)

namespace Stability

namespace Supremum


variable {x₀ : Total} {T ρ P M N R J δ l B : ℝ}
    {G : ℝ → Cell → Cell} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {D H : Flight.Field} {a : Mild.Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {χ : Pulse.Weight} {Y : Pulse.Exterior.Profile} {V₀ : ℝ → Cell}
    {b : Space} {t : ℝ} {f g : ℝ → Total}

variable {A L I E K W U C : ℝ}

variable {F : Symbol} {c : Retarded.Profile} {κ : Space → ℝ}


/-- Both paths are signed. The source in this statement includes angular gain and loss. -/
structure Signed (A : ℝ) (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i)
    (D H : Flight.Field) (f g : ℝ → Total) : Prop where
  cont : Continuous f
  source : Continuous g
  support : ∃ C : Set (ℝ × Point), IsCompact C ∧ ∀ t ∈ Icc 0 A, ∀ᵐ z ∂ν,
    (t,z.1,z.2.2) ∉ C → f t z = 0 ∧ g t z = 0
  path : ∀ t ∈ Ioo 0 A, HasDerivAt (fun s => Species.transport m q pm D H 1 s 0 (f s))
    (Species.transport m q pm D H 1 t 0 (g t)) t

variable (r : Signed T m q pm D H f g)
include r

theorem Signed.cut {φ : Pulse.Weight} (c : ∀ i, ContDiff ℝ 1 (φ i)) :
    ∃ ψ : Pulse.Weight, (∀ i, ContDiff ℝ 1 (ψ i)) ∧ (∀ i, HasCompactSupport (ψ i)) ∧
    ∀ t ∈ Icc 0 T, Pulse.moment ψ t (f t) = Pulse.moment φ t (f t) ∧
      Pulse.moment ψ t (g t) = Pulse.moment φ t (g t) ∧
      Pulse.moment (stream m q D H ψ) t (f t) =
      Pulse.moment (stream m q D H φ) t (f t) := by
  obtain ⟨C,cp,s⟩ := r.support
  obtain ⟨L,b⟩ := cp.exists_bound_of_continuousOn continuous_id.continuousOn
  let χ : ContDiffBump (0 : ℝ × Point) := ⟨|L|+1,|L|+2,by positivity,by linarith⟩
  let ψ : Pulse.Weight := fun i y => χ y * φ i y
  have e (i) (y) (_hy : y ∈ C) : ψ i =ᶠ[𝓝 y] φ i := by
    have l : dist y 0 < χ.rIn := by
      rw [dist_zero_right]
      exact lt_of_le_of_lt ((b y ‹y ∈ C›).trans (le_abs_self L)) (lt_add_one _)
    filter_upwards [closedBall_mem_nhds_of_mem l] with w hw
    simp [ψ,χ.one_of_mem_closedBall hw]
  refine ⟨ψ,fun i => (χ.contDiff (n:=1)).mul (c i),
    fun i => χ.hasCompactSupport.mul_right,fun t ht => ?_⟩
  refine ⟨?_,?_,?_⟩ <;> apply integral_congr_ae <;> filter_upwards [s t ht] with z h₀
  all_goals
    by_cases j : (t,z.1,z.2.2) ∈ C
    · have d := e z.2.1 _ j
      simp only [eval,stream,d.eq_of_nhds,d.fderiv_eq]
    · simp only [(h₀ j).1,(h₀ j).2,zero_mul]

theorem Signed.identity {φ : Pulse.Weight} (c : ∀ i, ContDiff ℝ 1 (φ i)) (ht : t ∈ Icc 0 T) :
    ∃ u : ℝ → ℝ, Continuous u ∧
      (∀ v ∈ Icc 0 T, u v = Pulse.moment φ v (g v)+Pulse.moment (stream m q D H φ) v (f v)) ∧
      (∫ v in (0:ℝ)..t, u v) = Pulse.moment φ t (f t)-Pulse.moment φ 0 (f 0) := by
  obtain ⟨ψ,d,s,w⟩ := r.cut c
  have a : Pulse.Test ψ := ⟨fun i => (d i).continuous,s⟩
  have b := stream_test m q D H d s pm
  have k := (a.continuous_moment r.source).add (b.continuous_moment r.cont)
  refine ⟨_,k,fun v hv => congrArg₂ (·+·) (w v hv).2.1 (w v hv).2.2,?_⟩
  rw [← (w t ht).1,← (w 0 ⟨le_rfl,ht.1.trans ht.2⟩).1]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (a.continuous_moment r.cont).continuousOn
    (fun y hs => pulled_probe m q pm D H (r.path y ⟨hs.1,hs.2.trans_le ht.2⟩) d s)
    (k.intervalIntegrable _ _)

theorem Signed.moments {φ : Ray → Pulse.Weight} (e : Family φ) :
    ContinuousOn (Function.uncurry (fun w s => Pulse.moment (φ w) s (f s))) (univ ×ˢ Icc 0 T) := by
  obtain ⟨C,cp,s⟩ := r.support
  exact e.moments r.cont cp (fun x hx => (s x hx).mono (fun _ j l => (j l).1))

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
