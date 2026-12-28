/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupWork

/-! # Angular transfer of the local error without inverse mesh loss -/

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

variable {k : MaxwellGroup.Kernel} {p : 0 ≤ T}
    {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T}

open Rel.Kernel.Local.Reaction (allSlots)

variable {x : Total} {s S X : ℝ}


theorem angular_bound (pm : ∀ i, 0 < m i) (e : Smooth F)
    (h : ∀ i, Measurable (rate i)) (sg : Sample.Singular L rate) (S : ℝ) :
    ∃ X ≥ 0, ∀ {b : Space} {J t C s δ : ℝ} {κ : Space → ℝ} {x : Total},
      Probe b J t κ → s ∈ Icc 0 t → 0 ≤ C → LocalBound (ball b (J-s)) C x → Cutoff L x →
      0 < δ → |t-s| ≤ S → ∀ w : Ray,
      |Pulse.moment (rayTest κ t w (Retarded.multiplier m F w)) s
        ((multi h δ).generator 1 δ x)| ≤ X*C := by
  obtain ⟨A,p,bnd⟩ := normal_operator pm e sg
  let D := (ball (0:Space) (L+1)).indicator (fun x => A / ‖x‖^2)
  let Z := fun z : Fin 6 × Space => |S| * D z.2
  have i : Integrable Z Species.μ :=
    (((Bath.AngleTest.majorant (L+1) A).integrable_indicator measurableSet_ball).comp_snd
      Measure.count).const_mul _
  have np : ∀ᵐ z ∂ν, z.2.2 ≠ 0 := by
    have a : ∀ᵐ x : Space ∂volume, x ≠ 0 := by simp [ae_iff]
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae a)
  refine ⟨|∫ z, Z z ∂Species.μ|,abs_nonneg _,?_⟩
  intro b J t C s δ κ x a hs pc box off pd st w
  rw [(ray_adjoint pm e h a.smooth a.compact off δ t s w).2,← Real.norm_eq_abs]
  have ik : Integrable κ := a.smooth.continuous.integrable_of_hasCompactSupport a.compact
  refine (norm_integral_le_of_norm_le
    ((ik.abs.comp_sub_right ((t-s) • (w:Space))).mul_prod (i.mul_const C)) ?_).trans ?_
  · filter_upwards [box,off,np] with z bz hz nz
    by_cases j : z.1 ∈ ball b (J-s)
    · by_cases l : z.2.2 ∈ closedBall (0:Space) L
      · have u : z.2.2 ∈ ball (0:Space) (L+1) :=
          mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp l).trans_lt (by linarith))
        simp only [Z,D,indicator_of_mem u,norm_mul,Real.norm_eq_abs]
        refine (mul_le_mul (bz j)
          (mul_le_mul (mul_le_mul_of_nonneg_right (st.trans (le_abs_self S)) (abs_nonneg _))
            (bnd _ w _ l nz δ pd) (abs_nonneg _) (by positivity))
          (by positivity) pc).trans ?_
        exact le_of_eq (by ring)
      have n : 0 ≤ Z z.2 := by
        by_cases m : z.2.2 ∈ ball (0:Space) (L+1)
        · simp only [Z,D,indicator_of_mem m]
          positivity
        simp [Z,D,m]
      rw [hz l,zero_mul,norm_zero]
      exact mul_nonneg (abs_nonneg _) (mul_nonneg n pc)
    simp [a.inside.zero hs w z.1 j]
  change (∫ z : Phase, |κ (z.1 - (t-s) • (w:Space))| * (Z z.2*C) ∂volume.prod Species.μ) ≤ _
  rw [integral_prod_mul (fun x => |κ (x - (t-s) • (w:Space))|) (fun y => Z y * C),
    integral_sub_right_eq_self (fun x => |κ x|),integral_mul_const]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) pc)
    (integral_nonneg (fun _ => abs_nonneg _))).trans
    (mul_le_of_le_one_left (by positivity) a.mass)

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
