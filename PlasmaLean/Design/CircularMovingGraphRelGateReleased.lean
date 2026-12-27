/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGateCommon
public import PlasmaLean.Design.CircularMovingGraphRelGateUncut

/-! # A smoothed pulse obeying the unrestricted spatial reaction and transfer law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
  {μ τ b : ℝ} {a : Preparation} {c : ℝ} {H : Space → Space}


open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (growth shift reach)

variable {x : Zone a c 1} {y : Zone a c 0.9} {e : ℝ} {v : TraceVacuum l j A B D E}



variable {T : ℝ} {p : 0 ≤ T}

/-- Spatial field smoothing and the finite angular step remain. Every
term in the local plasma law uses the actual populations on the whole
momentum space. The resulting support estimate depends on the kernel. -/
theorem ControlledBurn.uncut (h : ControlledBurn x y v H e T p) :
    ∃ (P : Parameters) (P₀ R N Q : ℝ), P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧
    0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
    ∀ L, 0 < L → ∃ w u₀, Initialized v H x y e 1 P.A P₀ R L w u₀ ∧
    ∀ k : MaxwellGroup.Kernel, ∃ D : Rel.Flight.Field,
      (∀ t x, D.val t x = ∫ y, k.f (x-y) • (H ∘ Dilation.back L) y) ∧

    ∃ s : Sensors, ∃ z : Source (charges e) T (P.loss+shift P) P.A N Q
      (combined P (s.theta a.p) (s.gain a.p P)),
    ∀ rate : Fin 6 → ℝ → ℝ, ∀ hr : ∀ i, Measurable (rate i), ∀ δ > 0, ∃ u f,
      Rel.Mild.Pulse z hr masses masses_pos k p D δ (L*R) w u₀ u f ∧
      Rel.Mild.Pulse.Uncut a.p P z hr δ u f w u₀ ∧
      ∀ t ∈ Icc 0 T, ∀ᵐ r ∂ν, r.2.2 ∉ Metric.closedBall 0
        (Q + T * Rel.Mild.Pulse.acceleration k (charges e) w u₀) → f t r = 0 := by

  obtain ⟨P,P₀,R,N,Q,ec,eq,hp,r,g,n,l,d,f⟩ := h.common
  refine ⟨P,P₀,R,N,Q,ec,eq,hp,r,g,n,l,?_⟩
  intro L pl
  obtain ⟨w,u₀,i,h₁⟩ := f L pl
  refine ⟨w,u₀,i,?_⟩
  intro k
  obtain ⟨D,j,h₂⟩ := h₁ k
  let F := max (Rel.Collision.A + 7000) (Q + T * Rel.Mild.Pulse.acceleration k (charges e) w u₀)
  have hi : Rel.Collision.A + 7000 ≤ F := le_max_left _ _
  let s := Sensors.radial (P.A+T*N) d F hi
  obtain ⟨z,h₃⟩ := h₂ F hi
  refine ⟨D,j,s,z,?_⟩
  intro rate hr δ pd
  obtain ⟨u,f,v,a₁⟩ := h₃ rate hr δ pd
  have m : ∀ t ∈ Icc 0 T, P.A+t*N ≤ s.v.M :=
    fun _ ht => add_le_add_right (mul_le_mul_of_nonneg_right ht.2 n) _
  exact ⟨u,f,v,v.uncut s a.p P a₁ m rfl
    (Rel.Transfer.Window.outer_plateau _ d F) (le_max_right _ _),
    fun _ ht => v.occupied s a.p P m ht⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
