/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedProbe

/-! # Scalar tests for the signed local Maxwell equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Maxwell

variable {t R L : ℝ} {a : Space} {D : Set Space}
    {X Y J G : Spacetime → Space} {ρ : Spacetime → ℝ}
    {A B U V : Space → Space} {φ : ℝ × Space → ℝ} {k : Space → ℝ}

/-- Tube tests can meet both time faces. -/
structure Compact (t : ℝ) (D : Set Space) (φ : ℝ × Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  support : ∀ s ∈ Icc 0 t, ∀ x ∉ D, (s,x) ∉ tsupport φ

def response (X Y J : Spacetime → Space) (e : Space) (φ : ℝ × Space → ℝ) (x : Spacetime) :=
  fderiv ℝ φ (x.fst,x.snd) (⟪X x,e⟫,cross e (Y x)) - φ (x.fst,x.snd) * ⟪J x,e⟫

def gauss (X : Spacetime → Space) (ρ : Spacetime → ℝ) (φ : ℝ × Space → ℝ) (x : Spacetime) :=
  fderiv ℝ φ (x.fst,x.snd) (0,X x) + φ (x.fst,x.snd)*ρ x

def face (A : Space → Space) (e : Space) (φ : ℝ × Space → ℝ) (t : ℝ) :=
  ∫ x, φ (t,x) * ⟪A x,e⟫

def Evolution (t : ℝ) (D : Set Space) (X Y J : Spacetime → Space)
    (A U : Space → Space) :=
  ∀ φ, Compact t D φ → ∀ e,
    face U e φ t - face A e φ 0 = ∫ x in sectionSet t D, response X Y J e φ x

def Gauss (t : ℝ) (D : Set Space) (X : Spacetime → Space) (ρ : Spacetime → ℝ) :=
  ∀ φ, Compact t D φ → (∫ x in sectionSet t D, gauss X ρ φ x) = 0

/-- The current has the physical sign in the electric equation. -/
structure Laws (t : ℝ) (D : Set Space) (E B J : Spacetime → Space) (ρ : Spacetime → ℝ)
    (E₀ B₀ Eₜ Bₜ : Space → Space) : Prop where
  ampere : Evolution t D E B J E₀ Eₜ
  faraday : Evolution t D B (-E) 0 B₀ Bₜ
  charge : Gauss t D E ρ
  magnetic : Gauss t D B 0

end Maxwell

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
