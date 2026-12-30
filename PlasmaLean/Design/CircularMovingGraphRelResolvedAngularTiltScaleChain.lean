/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaleResidual

/-! # Chain rule for the three scalar response arguments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

variable {m α ρ D r R M N ε : ℝ} {χ : ℝ → ℝ} {ℓ : Space → Space}
    {a : Space → Space → ℝ} {f : Response} {w : Ray} {p : Space} {ξ : ℝ}

open Rel.Collision
namespace Scale

def row (f : Response) (x : ℝ × ℝ × ℝ) := f x.1 x.2.1 x.2.2

theorem parts (h : Approximation r R M N ε f) (v t z u s q : ℝ) :
    fderiv ℝ (row f) (v,t,z) (u,s,q) =
    u*deriv (fun x => f x t z) v + s*deriv (fun x => f v x z) t + q*deriv (f v t) z := by
  let d := fderiv ℝ (row f) (v,t,z)
  have m : HasFDerivAt (row f) d (v,t,z) :=
    (h.smooth.differentiable (by simp) _).hasFDerivAt
  have a : deriv (fun x => f x t z) v = d (1,0,0) :=
    (m.comp_hasDerivAt (f:=fun x => (x,t,z)) (l:=row f) (l':=d) v ((hasDerivAt_id' v).prodMk
      ((hasDerivAt_const v t).prodMk (hasDerivAt_const v z)))).deriv
  have b : deriv (fun x => f v x z) t = d (0,1,0) :=
    (m.comp_hasDerivAt (f:=fun x => (v,x,z)) (l:=row f) (l':=d) t ((hasDerivAt_const t v).prodMk
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z)))).deriv
  have c : deriv (f v t) z = d (0,0,1) :=
    (m.comp_hasDerivAt (f:=fun x => (v,t,x)) (l:=row f) (l':=d) z ((hasDerivAt_const z v).prodMk
      ((hasDerivAt_const z t).prodMk (hasDerivAt_id' z)))).deriv
  rw [a,b,c]
  change d (u,s,q) = _
  rw [show (u,s,q) = u • (1,0,0) + s • (0,1,0) + q • (0,0,1) by ext <;> simp]
  simp only [map_add,map_smul,smul_eq_mul]

end Scale

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
