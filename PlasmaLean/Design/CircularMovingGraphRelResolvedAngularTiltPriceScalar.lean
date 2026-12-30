/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPricePeriods

/-! # Extension of a periodic magnetic gauge from an embedded torus -/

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

theorem descend (k : EmbeddedTorus R z) (p : Periodic P)
    (u v : Plane) (h : Forms.torusMap R z u = Forms.torusMap R z v) : P u = P v := by
  obtain ⟨m,n,e⟩ := k.injective u v h
  rw [e]
  exact (periodic_add_int
    (fun q => by rcases q with ⟨x,y⟩; simpa using p.first x y)
    (fun q => by rcases q with ⟨x,y⟩; simpa using p.second x y) u m n).symm

theorem scalar (k : EmbeddedTorus R z) (p : Periodic P) (f : ContDiff ℝ 1 P) :
    ∃ g : Space → ℝ, ContDiff ℝ 1 g ∧ ∀ q, g (Forms.torusMap R z q) = P q := by
  let K := Forms.torusMap R z
  let t := fun x : Space => {a : ℝ | ∀ q, K q = x → a = P q}
  have cv (x) : Convex ℝ (t x) := by
    intro a ha b hb r s _ _ e q hq
    rw [ha q hq,hb q hq,← add_smul,e,one_smul]
  have patch (x) : ∃ U ∈ 𝓝 x, ∃ g : Space → ℝ, ContDiffOn ℝ 1 g U ∧ ∀ y ∈ U, g y ∈ t y := by
    by_cases hx : x ∈ range K
    · obtain ⟨q,rfl⟩ := hx
      let D := fderiv ℝ K q
      obtain ⟨S,hS⟩ := D.toLinearMap.exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.mpr (k.immersion q))
      let L := S.toContinuousLinearMap
      let F := L ∘ K
      let E := ContinuousLinearEquiv.refl ℝ Plane
      have ck : ContDiff ℝ 1 K := k.contDiff_torusMap.of_le (by norm_num)
      have cf : ContDiffAt ℝ 1 F q := (L.contDiff.comp ck).contDiffAt
      have df : HasFDerivAt F (E : Plane →L[ℝ] Plane) q := by
        have e : L.comp D = (E : Plane →L[ℝ] Plane) := by
          apply ContinuousLinearMap.ext
          intro u
          exact DFunLike.congr_fun hS u
        rw [← e]
        exact L.hasFDerivAt.comp q (ck.differentiable one_ne_zero q).hasFDerivAt
      let B := cf.localInverse df one_ne_zero
      have l : ∀ᶠ y in 𝓝 q, B (F y) = y :=
        (cf.hasStrictFDerivAt df one_ne_zero).eventually_left_inverse
      let g := P ∘ B ∘ L
      have d : ContDiffAt ℝ 1 g (K q) := f.contDiffAt.comp _
        ((show ContDiffAt ℝ 1 B (L (K q)) from cf.to_localInverse df one_ne_zero).comp
          (K q) L.contDiff.contDiffAt)
      have h : ∀ᶠ y in 𝓝 (K q), ContDiffAt ℝ 1 g y ∧ g y ∈ t y := by
        filter_upwards [d.eventually (by simp),k.patch (s:={z|B (F z) = z}) l] with y a b
        refine ⟨a,?_⟩
        intro u hu
        obtain ⟨z,hz,rfl⟩ := b ⟨u,hu⟩
        exact (congrArg P (show B (L (K z)) = z from hz)).trans (descend k p _ _ hu.symm)
      exact ⟨_,h,g,fun _ e => e.1.contDiffWithinAt,fun _ e => e.2⟩
    · have cl : IsClosed (range K) := k.periodicTorus.isCompact_range_torusMap.isClosed
      exact ⟨_,cl.isOpen_compl.mem_nhds hx,fun _ => 0,contDiffOn_const,
        fun _ hy q hq => False.elim (hy ⟨q,hq⟩)⟩
  obtain ⟨g,h⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, Space) (n:=1) cv
    (fun x => by
      obtain ⟨U,hu,g,reg,m⟩ := patch x
      exact ⟨U,hu,g,reg.contMDiffOn,m⟩)
  exact ⟨g,contMDiff_iff_contDiff.mp g.contMDiff,fun q => h _ q rfl⟩

end Collar

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
