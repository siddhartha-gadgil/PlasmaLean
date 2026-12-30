/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceAtlas

/-! # Subtracting longitude and the straightened angle from a shell primitive -/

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

def adjusted (G : Space → Space) (c : ℝ) : Space → Space := G - c • toroidal

theorem subtract_longitude (k : EmbeddedTorus R z) (p : ∀ x y, 0 < R x y)
    {q : Plane} (g : LocalGauge (Forms.torusMap R z) G P q) (c : ℝ) :
    LocalGauge (Forms.torusMap R z) (adjusted G c) (fun r => P r - c * r.2) q := by
  have d := k.contDiff_torusMap.differentiable (by norm_num)
  unfold LocalGauge at *
  convert g.sub ((hasFDerivAt_snd (𝕜:=ℝ) (p:=q)).const_mul c) using 1
  apply ContinuousLinearMap.ext
  intro u
  simp [adjusted,longitude d p]

variable {X : Plane → Space} {t x : ℝ}

theorem shell_gauge
    (tr : WindingTrace (Forms.torusMap R z) X t x r b)
    (val : ∀ q, G (Forms.torusMap R z q) = tr.X q)
    (q : Plane) : LocalGauge (Forms.torusMap R z) G tr.F q := by
  have e : fderiv ℝ tr.F q =
      (innerSL ℝ (G (Forms.torusMap R z q))).comp (fderiv ℝ (Forms.torusMap R z) q) := by
    apply ContinuousLinearMap.ext
    intro u
    rw [val]
    exact (tr.dual q u).symm
  unfold LocalGauge
  rw [← e]
  exact (tr.af q trivial).differentiableAt.hasFDerivAt

/-- A periodic gauge whose derivative along the shell field exactly
removes the straightened angle and the longitudinal increment. -/
theorem shell_scalar (k : EmbeddedTorus R z) (p : ∀ a b, 0 < R a b)
    (tr : WindingTrace (Forms.torusMap R z) X t x r b)
    (val : ∀ q, G (Forms.torusMap R z q) = tr.X q) :
    ∃ f : Space → ℝ, ContDiff ℝ 1 f ∧
      ∀ y ∈ range (Forms.torusMap R z),
        ⟪adjusted G tr.c y,G y⟫ - fderiv ℝ f y (G y) = b*x * ⟪toroidal y,G y⟫ ∧
        r ≤ ⟪toroidal y,G y⟫ := by
  let Q := fun q : Plane => tr.F q - tr.c * q.2 - b * tr.A q
  have m : Periodic Q := by
    constructor
    · intro u v
      simp only [Q,tr.fx,tr.px]
      ring
    intro u v
    simp only [Q,tr.fu,tr.pu]
    ring
  obtain ⟨f,d,h⟩ := scalar k m ((tr.af.contDiff.sub (contDiff_const.mul contDiff_snd)).sub
    (contDiff_const.mul tr.aa.contDiff))
  refine ⟨f,d,?_⟩
  rintro _ ⟨q,rfl⟩
  obtain ⟨a,l,w,e,g⟩ := tr.flow q
  rw [← val] at e
  have u := k.contDiff_torusMap.differentiable (by norm_num)
  have lon := longitude u p q (a,l)
  rw [e] at lon
  rw [lon]
  refine ⟨?_,w⟩

  have act := (d.differentiable one_ne_zero _).hasFDerivAt.comp q (u q).hasFDerivAt
  rw [show f ∘ Forms.torusMap R z = Q from funext h] at act
  have v := subtract_longitude k p (shell_gauge tr val q) tr.c
  unfold LocalGauge at v
  have i := (v.sub ((tr.aa q trivial).differentiableAt.hasFDerivAt.const_mul b)).unique act
  have y := DFunLike.congr_fun i (a,l)
  simp only [ContinuousLinearMap.comp_apply,sub_apply,smul_apply,smul_eq_mul,innerSL_apply_apply,e,g] at y
  linarith only [y]

end Collar

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
