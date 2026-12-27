/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGatePulse
public import PlasmaLean.Design.CircularMovingGraphRelGateBound

/-! # Common initial data and a uniform phase box across all regularizations -/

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


def Measured (s : Sensors) (b : Rel.Calibrated) (P : Parameters) {N Q T : ℝ}
    (z : Source (charges e) T (P.loss+shift P) P.A N Q (combined P (s.theta b) (s.gain b P)))
    (p : 0 ≤ T) (k : MaxwellGroup.Kernel) (D : Rel.Flight.Field)
    (R : ℝ) (w : Total) (x₀ : MaxwellGroup.State) :=
  ∀ rate : Fin 6 → ℝ → ℝ, ∀ h : ∀ i, Measurable (rate i), ∀ δ > 0, ∃ u f,
    Rel.Mild.Pulse z h masses masses_pos k p D δ R w x₀ u f ∧ s.follows b P z h δ f

variable {T : ℝ} {p : 0 ≤ T}

/-- The two stepped fields and initial distribution are fixed before the
kernel, the stopping window or the angular step are chosen. -/
theorem ControlledBurn.common (h : ControlledBurn x y v H e T p) :
    ∃ (P : Parameters) (P₀ R N Q : ℝ), P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧
    0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧ ∃ d : 0 ≤ P.A+T*N,
    ∀ L, 0 < L → ∃ w u₀, Initialized v H x y e 1 P.A P₀ R L w u₀ ∧
    ∀ k : MaxwellGroup.Kernel, ∃ D : Rel.Flight.Field,
      (∀ t x, D.val t x = ∫ y, k.f (x-y) • (H ∘ Dilation.back L) y) ∧
    ∀ F, ∀ g : Rel.Collision.A + 7000 ≤ F,
    let s := Sensors.radial (P.A+T*N) d F g
    ∃ z : Source (charges e) T (P.loss+shift P) P.A N Q
      (combined P (s.theta a.p) (s.gain a.p P)),
      Measured s a.p P z p k D (L*R) w u₀ := by
  obtain ⟨P,P₀,R,N,Q,ec,eq,hp,r,g,n,l,d,f⟩ := h
  refine ⟨P,P₀,R,N,Q,ec,eq,hp,r,g,n,l,d,?_⟩
  intro L pl
  obtain ⟨_,i⟩ := f _ le_rfl
  obtain ⟨w,u₀,j,c⟩ := i L pl

  refine ⟨w,u₀,j,?_⟩
  intro k
  obtain ⟨D,jD,_⟩ := c k
  refine ⟨D,jD,?_⟩
  intro F g
  let s := Sensors.radial (P.A+T*N) d F g
  obtain ⟨z,_⟩ := f F g
  refine ⟨z,?_⟩
  intro rate hr δ pd
  obtain ⟨u,t,v⟩ := z.pulse hr masses masses_pos k p D pd
    (enlarge_start j.1.1 l) j.1.2.1 j.1.2.2
  exact ⟨u,t,v,s.follows_of_pulse a.p P n le_rfl v⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
