/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProductProjector

/-! # The radial speed cap handles live instants at zero momentum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ} {z : Book} {v w : I}
variable {u' : Transition.Jet State} {V : Set Book}
variable {f h X Y : Book → ℝ} {A B : Fin 3 → Marked → ℝ}
    {G : Fin 3 → State → ℝ} {a' : I}
variable {κ : ℝ} {q : Space} {j k l : Fin 3} {x : State}

open Stochastic

theorem left_travel (h : ContinuousOn (travel z) I) (a : t ∈ I) :
    Tendsto (fun n => travel z (leftEnd n t).val) atTop (𝓝 (travel z t)) :=
  (h _ a).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨left_time a,Eventually.of_forall fun n => (leftEnd n t).property⟩)

theorem projection_limit (κ M : ℝ) (j k : Fin 3)
    (h : ContinuousOn (travel z) I) (b : Bounds y i z M)
    (v : t ∈ I) (d : t ∈ lived z) :
    Tendsto (fun n => observedProjection κ M j k n (travel z (leftEnd n t).val))
      atTop (𝓝 (tangentPart κ (travel z t).2.2 j k)) := by
  have c := left_travel h v
  by_cases e : (travel z t).2.2 = 0
  · have m := (left_time v).eventually (lt_mem_nhds d.1)
    have q : tangentPart κ (travel z t).2.2 j k = 0 := by simp [e,tangentPart]
    rw [q]
    apply tendsto_const_nhds.congr'
    filter_upwards [m] with n r
    have s : (leftEnd n t).val ≤ t := preceding_le n v.1
    have u := (b.changes _ _ r.le s d.2).1
    rw [particleMomentum,particleMomentum,e,norm_zero,zero_sub,abs_neg,
      abs_of_nonneg (norm_nonneg _)] at u
    have l : t - (leftEnd n t).val ≤ 1 / ((n:ℝ)+1) := by
      rw [← abs_of_nonneg (sub_nonneg.mpr s),← Real.dist_eq,dist_comm]
      exact preceding_gap n v
    exact (ite_eq_right (not_lt.mpr (u.trans (mul_le_mul (le_abs_self _) l
      (sub_nonneg.mpr s) (abs_nonneg _))))).symm
  have w := (continuous_snd.snd.tendsto (travel z t)).comp c
  have a := (tangent_continuous κ j k e).tendsto.comp w
  have m : Tendsto (fun n : ℕ => |M| * (1 / ((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul |M|
  apply a.congr'
  filter_upwards [m.eventually_lt w.norm (norm_pos_iff.mpr e)] with n f
  exact (ite_eq_left f).symm

theorem Ledger.live_projection (p : Ledger D y i univ P Q) (κ : ℝ) (j k : Fin 3) :
    Approximation (labClock P) available
      (liveRead (observedProjection κ (y.u i).M j k))
      (activeRate (tangentMatrix κ j k)) := by
  apply p.live_approximation (g₀:=fun x => tangentPart κ x.2.2 j k)
    (observedProjection_meas κ (y.u i).M j k)
  · exact ⟨1,zero_le_one,Eventually.of_forall fun _ _ _ _ => observedProjection_norm ..⟩
  filter_upwards [p.continuous_paths,p.caps,p.inside] with z h b e t d
  have v : t ∈ I := ⟨(e first).1.1.trans d.1.le,d.2.trans (e last).1.2⟩
  exact projection_limit _ _ _ _ h.1 b.2.1 v d

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
