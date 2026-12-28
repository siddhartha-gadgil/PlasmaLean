/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityCapClosed
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityRadialExpansion

/-! # Simultaneous Euler invariance of all launch constraints -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

namespace Invariance


private theorem scalar {A B f g h ρ : ℝ}
    (a : f ∈ Icc 0 A) (b : g ∈ Icc 0 (ρ*A+B))
    (p : 0 ≤ h) (m : h*ρ ≤ 1) :
    f + h*(g-ρ*f) ∈ Icc 0 (A+h*B) := by
  have k : 0 ≤ 1-h*ρ := sub_nonneg.mpr m
  constructor
  · linarith only [mul_nonneg k a.1,mul_nonneg p b.1]
  linarith only [mul_le_mul_of_nonneg_left a.2 k,mul_le_mul_of_nonneg_left b.2 p]

variable {q : Fin 6 → ℝ} {ρ A N Q L : ℝ} {G : ℝ → Cell → Cell}

/-- One fixed time step works for all states and times. The shift
controls positivity, the reactants have zero additive growth, and
the spatially local controller preserves the momentum cutoff. -/
theorem tangent (src : Mild.Source q 10 ρ A N Q G) (l : Q ≤ L) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Icc (0:ℝ) 10, ∀ v ∈ Allowed A N L t, ∀ h ∈ Ioc (0:ℝ) r,
      v + h • (G t v - ρ • v) ∈ Allowed A N L (t+h) := by
  have a : 0 < ρ+1 := by linarith only [src.safe.loss]
  refine ⟨1/(ρ+1),by positivity,?_⟩
  intro t ht v hv h hh
  have k : h*ρ ≤ 1 := by linarith only [(le_div_iff₀ a).mp hh.2,hh.1]
  have e : ∀ᵐ y ∂Species.μ, (v + h • (G t v - ρ • v) : Cell) y =
      v y + h*(G t v y-ρ*v y) := by
    filter_upwards [Lp.coeFn_add v (h • (G t v - ρ • v)),Lp.coeFn_smul h (G t v - ρ • v),
      Lp.coeFn_sub (G t v) (ρ • v),Lp.coeFn_smul ρ v] with y a b c d
    rw [a,Pi.add_apply,b,Pi.smul_apply,c,Pi.sub_apply,d]
    rfl
  refine ⟨?_,?_,?_⟩
  · filter_upwards [e,hv.1,src.safe.gain t ht v hv.1] with y a m j
    rw [a,show A+(t+h)*N = A+t*N+h*N by ring]
    exact scalar m j hh.1.le k
  · filter_upwards [e,hv.2.1,src.consumes t ht v hv.1 hv.2.1] with y a m j d
    rw [a]
    have w := scalar (B:=0) (m d) (by simpa only [add_zero] using j d) hh.1.le k
    simpa only [mul_zero,add_zero] using w
  filter_upwards [e,hv.2.2,src.reach t ht L l v hv.2.2] with y a m j d
  rw [a,m d,j d]
  ring

/-- The auxiliary globally Lipschitz field need agree with the
physical source only at points satisfying the three constraints. -/
theorem propagate (src : Mild.Source q 10 ρ A N Q G) (l : Q ≤ L)
    {u : ℝ → Cell} {F : ℝ → Cell → Cell} {K : ℝ}
    (a : Expansion u F) (k : 0 ≤ K)
    (lip : ∀ t v, ‖F t (u t)-F t v‖ ≤ K*‖u t-v‖)
    (agree : ∀ t ∈ Icc (0:ℝ) 10, ∀ v ∈ Allowed A N L t, F t v = G t v - ρ • v)
    (init : u 0 ∈ Allowed A N L 0) :
    ∀ t ∈ Icc (0:ℝ) 10, u t ∈ Allowed A N L t := by
  obtain ⟨r,p,s⟩ := tangent src l
  intro t ht
  refine invariant a k lip init (closed A N L) p ?_ ht
  intro w hw v hv h hh
  rw [agree _ hw _ hv]
  exact s w hw v hv h hh

end Invariance

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
