/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffSource
public import PlasmaLean.Design.CircularMovingGraphRelMildPulse
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosinePhysical
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothUnit
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffTest
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffSphere
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
public import Mathlib.Analysis.Fourier.LpSpace

/-! # Driven fields of the kinetic pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

open Metric Real
open scoped RealInnerProductSpace
namespace Kirchhoff

open Kernel
open Vacuum
open scoped ContDiff

open Bath.Burn.Rel.Flight.Species

open Bath.Burn.Rel.Flight
variable {T : ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {g : ℝ → State}

theorem cumulative {u₀ : State} (c : Continuous g) (s : ℝ)
    (z : ∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → divergence u₀ φ ψ = 0) (φ : ScalarTest) :
    divergence (∫ y in (0:ℝ)..s, g y) φ 0 = divergence (forced u₀ g s) φ 0 := by
  have h := z φ 0 (by simpa only [FunLike.coe_zero] using (HasCompactSupport.zero : HasCompactSupport (0 : Space → ℂ)))
  rw [divergence,neg_eq_zero] at h
  rw [divergence,divergence,gauss u₀ (c.intervalIntegrable _ _) (gradient_graph φ 0),h,zero_add]
  exact congrArg Neg.neg ((innerSL ℂ _).intervalIntegral_comp_comm (c.intervalIntegrable _ _)).symm

end Kirchhoff
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup

namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields Set MeasureTheory Filter Topology MaxwellGroup Flight Flight.Species RelJump
open MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (v : Pulse a h m pm k p D δ R x₀ u₀ u f)

def Pulse.drive (_ : Pulse a h m pm k p D δ R x₀ u₀ u f) (r : ℝ) : MaxwellGroup.State :=
  -k.source (current m q pm (f r))

theorem Pulse.drive_cont : Continuous v.drive :=
  (k.source_cont.comp ((current m q pm).continuous.comp v.evolution.equation.cont)).neg

theorem Pulse.driven (s : Window T) : u s = forced u₀ v.drive s.val := by
  rw [v.evolution.field.equation]
  rw [duhamel _ (extend_cont _ _),duhamel _ v.drive_cont]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  dsimp only
  have h' := uIcc_subset_Icc ⟨le_rfl,p⟩ s.property hr
  change MaxwellGroup.free _ (-k.source (current m q pm (f (projIcc 0 T p r).val))) = _
  rw [show (projIcc 0 T p r).val = r from congrArg Subtype.val (projIcc_of_mem p h')]
  rfl

theorem Pulse.charge_law
    (z : ∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → MaxwellGroup.divergence u₀ φ ψ = 0)
    (t : Window T) : ChargeLaw v.drive (fun s => localQ q k (f s)) t.val := by
  intro s hs φ hφ
  let y : Window T := ⟨s,hs.1,hs.2.trans t.property.2⟩
  rw [cumulative v.drive_cont s z,← v.driven y,v.constraints y φ 0 hφ (by simpa only [FunLike.coe_zero] using (HasCompactSupport.zero : HasCompactSupport (0 : Space → ℂ)))]
  exact source_charge q k (f s) φ hφ

theorem Pulse.difference (s : Window T) :
    u s - MaxwellGroup.free s.val u₀ = forced 0 v.drive s.val := by
  rw [v.driven,duhamel _ v.drive_cont,duhamel _ v.drive_cont,map_zero,zero_add]
  abel

include v in
theorem Pulse.retarded
    (z : ∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → MaxwellGroup.divergence u₀ φ ψ = 0)
    (t : Window T) {A : Space → Space} (c : ContDiff ℝ ∞ A) (b : HasCompactSupport A) :
    let Y := u t - MaxwellGroup.free t.val u₀
    (∫ x, ⟪readE (Y x), A x⟫) =
      (∫ s in (0:ℝ)..t.val, electricKernel (localJ m q pm k (f s)) (localQ q k (f s))
        A (t.val-s)) ∧
    (∫ x, ⟪readB (Y x), A x⟫) =
      ∫ s in (0:ℝ)..t.val, magneticKernel (localJ m q pm k (f s)) A (t.val-s) := by
  dsimp only
  rw [v.difference]
  exact ⟨driven_E v.drive_cont (fun s => source_current m q pm k (f s)) t.property.1
    (v.charge_law z t) c b,driven_B v.drive_cont (fun s => source_current m q pm k (f s))
    _ (c.of_le (by simp)) b⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
