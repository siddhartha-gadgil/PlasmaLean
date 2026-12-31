/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompositeLipschitz

/-! # The charged relaxation rate for all differential source spectra -/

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
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Charged
variable {B : ℝ} {g : Cell → Species.Momentum → ℝ}

def Spectra (a : Space → Cell) (U A Z : Total)
    (t η C : ℝ) (g : Cell → Species.Momentum → ℝ) :=
  PhaseBound (min t η * C) (fun z p =>
    g (a z) p - g (atPoint U z) p - (g (atPoint A z) p - g (atPoint Z z) p)) ∧
  (η ≤ t → PhaseBound (η * C) (fun z p => g (a z) p - g (atPoint U z) p))

theorem PhaseRead.spectra (m : PhaseRead b L g) (p : 0 < B) :
    ∃ C > (0:ℝ), ∀ {α K} {r : Physical d L hi α K} {Y t η X U A Z},
    0 ≤ t → 0 ≤ η → Comparison r Y t η B X U A Z → (η ≤ t → Along X U (η*B)) →
      Spectra (r.cells t) U A Z t η C g := by
  obtain ⟨D,q,l⟩ := m
  refine ⟨2*D*B+1,by positivity,?_⟩
  intro α K r Y t η X U A Z pt pe j k
  have v : D*(min t η*B) + D*(min t η*B) ≤ min t η * (2*D*B+1) :=
    by nlinarith only [le_min pt pe]
  constructor
  · rcases j.pairs with ⟨_,w,y⟩|⟨w,y⟩
    · obtain ⟨P,i,u⟩ := l j.vessel j.free w
      obtain ⟨Q,h,a⟩ := l j.core j.launch y
      refine ⟨_,(i.sub h).mono v,?_⟩
      filter_upwards [j.actual,u,a] with z e x y
      filter_upwards [x,y] with p w v
      rw [Pi.sub_apply,w,v,e]; abel
    obtain ⟨P,i,u⟩ := l j.vessel j.core w
    obtain ⟨Q,h,a⟩ := l j.free j.launch y
    refine ⟨_,(i.sub h).mono v,?_⟩
    filter_upwards [j.actual,u,a] with z e x y
    filter_upwards [x,y] with p w v
    rw [Pi.sub_apply,w,v,e]
  intro a
  obtain ⟨P,i,u⟩ := l j.vessel j.core (k a)
  have q : 0 ≤ D*(η*B) := by positivity
  have e : D*(η*B) ≤ η * (2*D*B+1) := by nlinarith only [q,pe]
  refine ⟨P,i.mono e,?_⟩
  filter_upwards [j.actual,u] with z e x
  rwa [e] at x

/-- The same comparison populations give the full kinetic source and
its isolated fusion part, including neutron production. The initial
correction is a difference of two nonlinear rates. -/
theorem Controlled.spectra (c : Controlled d L hi) (h : Chamber d L hi)
    (f : L ≤ F) (y : Isotropic d L hi Y) :
    ∃ H > (0:ℝ), ∃ C > (0:ℝ), ∃ D > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc 0 10, ∃ U A Z : Total,
        ⇑U =ᵐ[Species.ν] ⇑(Y t) ∧
        ⇑A =ᵐ[Species.ν] spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α t ∧
        ⇑Z =ᵐ[Species.ν] radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) ∧
        Spectra (r.cells t) U A Z t η C (rawLaw v.a.p b.P) ∧
        Spectra (r.cells t) U A Z t η D (Fast.fusion v.a.p b.P) := by
  obtain ⟨H,p,B,k,g⟩ := c.pairs h y
  obtain ⟨C,w,i⟩ := (raw_read b hi f).spectra (hi:=hi) (d:=d) k
  obtain ⟨D,j,l⟩ := (fusion_read b hi f).spectra (hi:=hi) (d:=d) k
  refine ⟨H,p,C,w,D,j,?_⟩
  intro η e α n a K r t u
  obtain ⟨X,U,A,Z,q,l₀⟩ := g η e α n a r t u
  exact ⟨U,A,Z,q.radial,q.angular,q.initial,i u.1 e.1.le q l₀,l u.1 e.1.le q l₀⟩

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
