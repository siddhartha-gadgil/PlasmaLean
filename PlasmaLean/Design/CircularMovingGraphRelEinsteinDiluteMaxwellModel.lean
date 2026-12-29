/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteMaxwellVacuum

/-! # Both model evolution laws for arbitrary vector tests in the vessel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace DiluteMaxwell

open Bath.Burn.Rel.Einstein Grey

open Fields.QSRank Discrepancy.Rays.Maxwell
open scoped Interval

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {pr : Rel.Kernel.Preparation} {a c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone pr c 1} {y : Rel.Kernel.Zone pr c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open MeteredRun
open MaxwellGroup Discrepancy.Rays.Maxwell.Actual


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

theorem model (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    {Z : Actual.Put} {X Y : Actual.Reader} (h : Actual.Signed Z X Y)
    {F G J : Field}
    (source : ∀ᵐ u ∂volume.restrict (Ioc (0:ℝ) 10), ∀ᵐ z,
      -X ((-r.run.J u : MaxwellGroup.State) z) = J u z)
    (lift : ∀ A, Probe (Dilation.back Λ ⁻¹' W) A → ∃ B : MaxwellGroup.State,
      (∀ t, (∫ z, ⟪Y (B z),fieldCurl (fun y => A (t,y)) z⟫) = 0) ∧
      ∀ᵐ z, ∀ t, (t,z) ∈ tsupport A →
        X (wave r t z + B z) = F t z ∧ Y (wave r t z + B z) = G t z) :
    Evolves (Dilation.back Λ ⁻¹' W) 10 F G J := by
  intro t ht A p
  obtain ⟨B,curl,read⟩ := lift A p
  have eq (s : ℝ) : (∫ z, ⟪F s z,A (s,z)⟫) =
      (∫ z, ⟪X ((wave r s + B : MaxwellGroup.State) z),A (s,z)⟫) := by
    apply integral_congr_ae
    filter_upwards [read,Lp.coeFn_add (wave r s) B] with z hz add
    rw [add,Pi.add_apply]
    by_cases a : (s,z) ∈ tsupport A
    · rw [(hz _ a).1]
    rw [(off p.reg a).1,inner_zero_right,inner_zero_right]
  have j := signed_constant h ht.1 (r.run.run 0).u₀ B
    (g := fun u => -r.run.J u) (r.run.whole.timeInt.neg.integrableOn)
    p.reg p.compact curl
  rw [eq t,eq 0,wave,wave,MaxwellGroup.initial,j]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) source]
    with u src
  apply integral_congr_ae
  filter_upwards [read,src,Lp.coeFn_add (wave r u) B] with z hz h add
  change Actual.action A u z (X ((wave r u+B : MaxwellGroup.State) z))
    (Y ((wave r u+B : MaxwellGroup.State) z)) (-X ((-r.run.J u : MaxwellGroup.State) z)) = _
  rw [add,Pi.add_apply,h]
  by_cases a : (u,z) ∈ tsupport A
  · rw [(hz _ a).1,(hz _ a).2]
    rfl
  obtain ⟨i,j,k⟩ := off p.reg a
  simp only [Actual.action,i,j,k,inner_zero_right]

theorem model_ampere (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) :
    Evolves (Dilation.back Λ ⁻¹' W) 10 (basisE r) (basisB r) (Conduction.density r) := by
  refine model r electric_sign ((source_at r).mono fun _ h => h.mono fun _ x => x.1) ?_
  intro A p
  obtain ⟨B,a,c,_⟩ := p.extension (background w Λ)
  refine ⟨B,c,?_⟩
  filter_upwards [a] with z h t g
  rw [map_add,map_add,h.1,h.2 t g,add_zero]
  exact ⟨rfl,rfl⟩

theorem model_faraday (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) :
    Evolves (Dilation.back Λ ⁻¹' W) 10 (basisB r) (-(basisE r)) 0 := by
  refine model r magnetic_sign ?_ ?_
  · filter_upwards [source_at r] with t h
    filter_upwards [h] with z u
    rw [u.2,neg_zero]
    rfl
  intro A p
  obtain ⟨B,a,_,c⟩ := p.extension (background w Λ)
  refine ⟨B,c,?_⟩
  filter_upwards [a] with z h t g
  rw [neg_apply,map_add,map_add,h.1,h.2 t g,add_zero]
  exact ⟨rfl,rfl⟩

end DiluteMaxwell
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
