/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceAction

/-! # The return pressure forces strictly larger longitudinal circulation -/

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
open Real Forms Contract

namespace Collar
open Design.RationalStellarator Newton
open scoped Manifold

variable {R z S w : ℝ → ℝ → ℝ} {K : Plane → Space} {P : Plane → ℝ}
variable {Ω : Set Space} {G Y : Space → Space} {a b c r s κ ξ η : ℝ}

variable {t x y : ℝ}

/-- Since the pressure jump is positive, the return field paired
with its jump is strictly positive. Evaluate at a tilted critical
point to compare the corresponding two longitudinal periods. -/
theorem jump_action (u : MarkedSeed K (G ∘ K) ξ b)
    (tr : WindingTrace K (G ∘ K) t η r 0) (pr : 0 < r) (pt : 0 < t) :
    b*η < tr.c-u.c := by
  let Q := tr.F - u.F
  have i : ∀ x y, Q (x+2*π,y) = Q (x,y)+2*π*(-b) := by
    intro a v
    simp only [Q,Pi.sub_apply,tr.fx,u.fx]
    ring
  have j : ∀ x y, Q (x,y+2*π) = Q (x,y)+2*π*(tr.c-u.c) := by
    intro a v
    simp only [Q,Pi.sub_apply,tr.fu,u.fu]
    ring
  obtain ⟨q,h⟩ := tilt_critical (F:=tr.F-u.F) (tr.af.contDiff.sub u.af.contDiff) tr.aa.contDiff
    i j tr.px tr.pu
  obtain ⟨v,w,p,a,g⟩ := tr.flow q
  specialize h (v,w)
  rw [fderiv_sub (tr.af q trivial).differentiableAt
    (u.af q trivial).differentiableAt,sub_apply,← tr.dual,← u.pot,a,g] at h
  rw [← inner_sub_left] at h
  have e := tr.jump q
  have n : 0 ≤ ‖tr.X q - (G ∘ K) q‖^2 := sq_nonneg _
  rw [norm_sub_sq_real] at n
  rw [inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm] at h
  refine lt_of_mul_lt_mul_right ?_ (pr.trans_le p).le
  linarith only [h,n,e,pt]

/-- A single collar and a single frequency tolerance suffice for
all neighboring return tori and all positive return pressure jumps. -/
theorem separate (k : EmbeddedTorus R z) (p : ∀ a b, 0 < R a b)
    (vac : VacuumField Ω G) (sub : range (Forms.torusMap R z) ⊆ Ω)
    {X : Plane → Space} (tr : WindingTrace (Forms.torusMap R z) X t x r b) (pr : 0 < r)
    (val : ∀ q, G (Forms.torusMap R z q) = tr.X q) (py : 0 < b*y) :
    ∃ U : Set Space, IsOpen U ∧ range (Forms.torusMap R z) ⊆ U ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ {S w : ℝ → ℝ → ℝ} {ξ η s a : ℝ},
      |ξ-x| < h → |η-y| < h →
      EmbeddedTorus S w → (∀ x y, 0 < S x y) → range (Forms.torusMap S w) ⊆ U →
      MarkedSeed (Forms.torusMap S w) (G ∘ Forms.torusMap S w) ξ b →
      ∀ u : WindingTrace (Forms.torusMap S w) (G ∘ Forms.torusMap S w) s η a 0,
        0 < a → 0 < s → tr.c < u.c := by
  obtain ⟨U,h,i,f,d,bd⟩ := near_action k p vac sub tr pr val
    (show b*x-b*y/2 < b*x by linarith)
  refine ⟨U,h,i,?_⟩
  have w : Continuous (fun t => 2*|b| * t) := by fun_prop
  have l : 2*|b| * (0:ℝ) < b*y/2 := by linarith
  filter_upwards [nhdsWithin_le_nhds (w.continuousAt.preimage_mem_nhds
    (gt_mem_nhds l))] with ε small
  intro S w ξ η s a p₁ p₂ k pos m u t e r
  have j := action_lower k pos u d (fun q => bd _ (m (mem_range_self q)))
  have z := jump_action u t e r
  have f₁ := (abs_le.mp (show |b*(ξ-x)| ≤ |b| * ε by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left p₁.le (abs_nonneg _))).2
  have f₂ := (abs_le.mp (show |b*(η-y)| ≤ |b| * ε by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left p₂.le (abs_nonneg _))).1
  change 2*|b| * ε < b*y/2 at small
  linarith only [j,z,f₁,f₂,small]

end Collar

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
