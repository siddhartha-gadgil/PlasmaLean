/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEndpointFactor

/-! # Arbitrarily small graph charts with the full nonlinear energy bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {T S Φ : Space ≃ₜ Space}


open FiniteLift

/-- The graph chart can be made as small as needed in the uniform norm,
while keeping the estimates that absorb all nonlinear remainders. -/
theorem material_charts (u : WallData v H μ p q b i o U J D W Ψ C)
    (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) {ε : ℝ} (pe : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ f g : Label, FiniteLift.Regular f → FiniteLift.Regular g →
      radius f g ≤ δ → ∃ V Φ, Motion i o Ψ W f g V Φ ∧ Size V 1 ∧ Size V ε ∧
        TrialBound v H V μ p q W f g i o C := by
  obtain ⟨L,c,k⟩ := ((compatible u).and (eventually_ge_atTop (1/ε))).exists
  obtain ⟨δ,p,t⟩ := lifts u c
  refine ⟨δ,p,?_⟩
  intro f g cf cg small
  obtain ⟨V,Φ,w,h,sz,b,tiny,pay⟩ := t f g cf cg small
  have lb : 1 ≤ L*ε := (div_le_iff₀ pe).mp k
  have l : h ≤ ε := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(2+L) by have := c.1; positivity)
    linarith only [tiny,lb,pe]
  have bound (r : ℝ) (m : h ≤ r) : Size V r :=
    fun x => ⟨(sz x).1.trans m,(sz x).2.trans m⟩
  refine ⟨V,Φ,w,bound 1 b,bound ε l,?_⟩
  intro γ pg r
  obtain ⟨n,_,half⟩ := r.estimate u w.wall
  refine ⟨n,r.internal_nonneg pg pm pp pq w.map.pos,half,?_⟩
  linarith only [summed u w.wall w.smooth sz w.map.pos r pg c b tiny,pay]

/-- The physical maps give a trial with precisely the prescribed
three-region potential. This also certifies that the bound on total
density error is the one for those very maps. -/
theorem material_trial (u : WallData v H μ p q b i o U J D W Ψ C)
    {η : ℝ} (c : Endpoint.Radius v η)
    (w : Motion i o Ψ W f g V Φ) (h : Size V (η/2))
    {P Q : Space ≃ₜ Space}
    (a : Deforms (core v.R v.z) (Φ '' core v.R v.z) (η/2) P)
    (d : Deforms (core v.S v.w \ core v.R v.z)
      ((Φ '' core v.S v.w) \ (Φ '' core v.R v.z)) (η/2) Q)
    (y : Allowed (W \ core v.S v.w) Φ (H+v.correction.Y) Y)
    {γ : ℝ} (pg : 1 < γ) (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    ∃ r : Trial v W γ,
      r.changeEnergy H V μ p q = potential v W μ p q γ Φ P Q Y - base v H W μ p q γ ∧
      μ * min p q * (materialDensityError v P Q)^2 ≤ 2 * volume.real W * r.internal V μ p q := by
  rw [← image_sdiff Φ.injective] at d
  obtain ⟨T,m,rfl⟩ := a.factor w.map h
  obtain ⟨S,n,rfl⟩ := d.factor w.map h
  obtain ⟨Z,z,eq⟩ := endpoint_realized u c w (.inr m) (.inr n) y
  refine ⟨Trial.endpoint u c (.inr m) (.inr n) z γ,eq γ,?_⟩
  rw [material_density m n]
  exact Trial.endpoint_density u c (.inr m) (.inr n) z pg w pm pp pq

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
