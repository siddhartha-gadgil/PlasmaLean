/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceDual

/-! # Three-direction detection on every sufficiently close return surface -/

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

/-- Passing strictly enclosing height levels is independent of all
magnetic and pressure data. -/
def Encloses (K J : Plane → Space) : Prop :=
  ∀ e : Space, ‖e‖ = 1 → ∀ q, ∃ u, ⟪e,K q⟫ ≤ ⟪e,J u⟫

theorem encloses {J : Plane → Space} {O : Set Space}
    (k : range K ⊆ O) (o : IsOpen O) (c : IsCompact (closure O))
    (e : closure O = O ∪ range J) : Encloses K J := by
  intro v l q
  have y := subset_closure (k (mem_range_self q))
  obtain ⟨x,g,h⟩ := c.exists_isMaxOn ⟨_,y⟩ (innerSL ℝ v).continuous.continuousOn
  have n : x ∉ O := by
    intro z
    have i : IsLocalMax (innerSL ℝ v) x :=
      (eventually_mem_set.mpr (o.mem_nhds z)).mono fun _ m => h (subset_closure m)
    have b := i.fderiv_eq_zero
    rw [ContinuousLinearMap.fderiv] at b
    have w := DFunLike.congr_fun b v
    change ⟪v,v⟫ = 0 at w
    rw [real_inner_self_eq_norm_sq,l] at w
    norm_num at w
  rw [e] at g
  obtain ⟨u,rfl⟩ := g.resolve_left n
  exact ⟨u,h y⟩

variable {t x y : ℝ} {X : Plane → Space} {Θ : ℝ → ℝ → ℝ}

/-- Once the shell field has been selected, the gap between the
two surfaces can be arbitrarily small. No lower bound on the angle
of the two fields, and no norm bound for the return parametrization,
is needed in selecting this collar. -/
theorem nearby (k : EmbeddedTorus R z) (p : ∀ a b, 0 < R a b)
    (j : PoloidalAngle R z (fun _ => 1) (fun _ => 0) Θ)
    (vac : VacuumField Ω G) (sub : range (Forms.torusMap R z) ⊆ Ω)
    (tr : WindingTrace (Forms.torusMap R z) X t x r b) (pr : 0 < r)
    (val : ∀ q, G (Forms.torusMap R z q) = tr.X q) (py : 0 < b*y) :
    ∃ U : Set Space, IsOpen U ∧ range (Forms.torusMap R z) ⊆ U ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ {S w : ℝ → ℝ → ℝ} {ξ η s a : ℝ},
      |ξ-x| < h → |η-y| < h →
      EmbeddedTorus S w → (∀ x y, 0 < S x y) → range (Forms.torusMap S w) ⊆ U →
      Encloses (Forms.torusMap R z) (Forms.torusMap S w) →
      MarkedSeed (Forms.torusMap S w) (G ∘ Forms.torusMap S w) ξ b →
      ∀ u : WindingTrace (Forms.torusMap S w) (G ∘ Forms.torusMap S w) s η a 0,
        0 < a → 0 < s → (∀ q, ∀ l : ℝ, u.X q ≠ l • G (Forms.torusMap S w q)) →
        Active (G ∘ Forms.torusMap S w) u.X := by
  obtain ⟨U,o,h,a⟩ := separate k p vac sub tr pr val py
  obtain ⟨W,o',h',d⟩ := polar_gauge k p j vac sub tr val
  refine ⟨U ∩ W,o.inter o',subset_inter h h',?_⟩
  filter_upwards [a] with m l
  intro S w ξ η s r i j b t M u v y r₁ p₁ gap e n
  obtain ⟨c,⟨q,lq⟩,f,g⟩ := d e n
  obtain ⟨z,z₁⟩ := u e n q
  exact detects b t v y gap (l i j b t (M.trans inter_subset_left) v y r₁ p₁)
    (fun q => g _ (M (mem_range_self q)).2) ⟨z,lq.trans_le z₁⟩

end Collar

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
